import ConsequentialistCatastrophe.SpecificationComplexity
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# ConsequentialistCatastrophe.Goldilocks

Formalization of Section 5 and Appendix A.3 of Marklund, Infanger, & Van Roy (2026),
*"Consequentialist Objectives and Catastrophe"* (arXiv:2603.15017v3):

* **Lemma 7** (`lemma7_gibbs_unique_maximizer`): Unique KL-regularized Gibbs maximizer `P̂_{Q,λ}`.
* **Lemma 8** (`lemma8_gibbs_deriv_zero`): First derivative `d/dλ P̂_{Q,λ}(π)|_{λ=0}`.
* **Definition 2** (`HasIndepNoise`): Independent noise with scaling `k > 0` and shift `m`.
* **Lemma 9** (`lemma9_indep_noise_quad`) & **Corollary 5** (`corollary5_indep_noise_pointwise`).
* **Lemma 10** (`lemma10_regValue_deriv_zero`): `d/dλ V̂_{Q,λ}|_{λ=0} = k · E[Var_Q(f* | ρ*, r*)]`.
* **Theorem 3** (`theorem3_goldilocks_law`): Goldilocks' Law via a discrete binary-erasure proxy
  `r̂ = B · r*` (`B ~ Bern(ε)`) achieving `I(r*; r̂) ≤ K` and `V̂_λ > V₀`.
-/

open scoped BigOperators
open Finset

namespace ConsequentialistCatastrophe

/-! ## 1. KL-Regularized Gibbs Policy (Lemmas 7 & 8) -/

section Gibbs

variable {Pol : Type*} [Fintype Pol]

/-- Partition function `Z_λ = ∑_π Q(π) exp(λ f̂(π))`. -/
noncomputable def gibbsZ (Q : FinProb Pol) (fHat : Pol → ℝ) (lam : ℝ) : ℝ :=
  ∑ π, Q.p π * Real.exp (lam * fHat π)

theorem gibbsZ_pos (Q : FinProb Pol) (fHat : Pol → ℝ) (lam : ℝ) :
    0 < gibbsZ Q fHat lam := by
  unfold gibbsZ
  have h1 : ∃ π₀ : Pol, 0 < Q.p π₀ := by
    by_contra hall
    push_neg at hall
    have h0 : ∑ π : Pol, Q.p π = 0 := sum_eq_zero fun π _ => le_antisymm (hall π) (Q.nonneg π)
    linarith [Q.sum_eq_one]
  obtain ⟨π₀, hπ₀⟩ := h1
  have hle : Q.p π₀ * Real.exp (lam * fHat π₀) ≤ ∑ π : Pol, Q.p π * Real.exp (lam * fHat π) :=
    Finset.single_le_sum (f := fun π => Q.p π * Real.exp (lam * fHat π))
      (fun π _ => mul_nonneg (Q.nonneg π) (Real.exp_pos (lam * fHat π)).le) (mem_univ π₀)
  exact lt_of_lt_of_le (mul_pos hπ₀ (Real.exp_pos (lam * fHat π₀))) hle

theorem gibbsZ_zero (Q : FinProb Pol) (fHat : Pol → ℝ) :
    gibbsZ Q fHat 0 = 1 := by
  unfold gibbsZ
  simp [Q.sum_eq_one]

/-- KL-regularized Gibbs policy `P̂_{Q,λ}(π) = Q(π) exp(λ f̂(π)) / Z_λ`. -/
noncomputable def gibbsPolicy (Q : FinProb Pol) (fHat : Pol → ℝ) (lam : ℝ) : FinProb Pol where
  p π := Q.p π * Real.exp (lam * fHat π) / gibbsZ Q fHat lam
  nonneg π := div_nonneg (mul_nonneg (Q.nonneg π) (Real.exp_pos _).le) (gibbsZ_pos Q fHat lam).le
  sum_eq_one := by
    rw [← sum_div]; exact div_self (gibbsZ_pos Q fHat lam).ne'

theorem gibbsPolicy_zero (Q : FinProb Pol) (fHat : Pol → ℝ) :
    gibbsPolicy Q fHat 0 = Q := by
  ext π
  simp [gibbsPolicy, gibbsZ_zero]

/-- Regularized objective `g_λ(P) = λ E_P[f̂] - d_KL(P ‖ Q)`. -/
noncomputable def regObj (Q : FinProb Pol) (fHat : Pol → ℝ) (lam : ℝ) (P : FinProb Pol) : ℝ :=
  lam * P.expect fHat - klDiv P Q

/-- Exact variational identity: `g_λ(P) = log Z_λ - d_KL(P ‖ P̂_{Q,λ})` for `P ≪ Q`. -/
theorem regObj_eq_logZ_sub_klDiv (Q : FinProb Pol) (fHat : Pol → ℝ) (lam : ℝ)
    (P : FinProb Pol) (habs : AbsCont P Q) :
    regObj Q fHat lam P =
      Real.log (gibbsZ Q fHat lam) - klDiv P (gibbsPolicy Q fHat lam) := by
  have hZ_pos : 0 < gibbsZ Q fHat lam := gibbsZ_pos Q fHat lam
  have hkl : klDiv P (gibbsPolicy Q fHat lam) =
      klDiv P Q - lam * P.expect fHat + Real.log (gibbsZ Q fHat lam) := by
    unfold klDiv FinProb.expect
    have hterm : ∀ π, klTerm (P.p π) ((gibbsPolicy Q fHat lam).p π) =
        klTerm (P.p π) (Q.p π) - lam * (P.p π * fHat π) + P.p π * Real.log (gibbsZ Q fHat lam) := by
      intro π
      unfold klTerm gibbsPolicy
      dsimp only
      split_ifs with hp0
      · simp [hp0]
      · have hp_pos : 0 < P.p π := lt_of_le_of_ne (P.nonneg π) (Ne.symm hp0)
        have hq_pos : 0 < Q.p π := lt_of_le_of_ne (Q.nonneg π) (fun h => hp0 (habs π h.symm))
        have hexp_pos : 0 < Real.exp (lam * fHat π) := Real.exp_pos _
        have hdiv : P.p π / (Q.p π * Real.exp (lam * fHat π) / gibbsZ Q fHat lam) =
            (P.p π / Q.p π) * gibbsZ Q fHat lam / Real.exp (lam * fHat π) := by
          field_simp [hq_pos.ne', hexp_pos.ne', hZ_pos.ne']
        rw [hdiv, Real.log_div (mul_pos (div_pos hp_pos hq_pos) hZ_pos).ne' hexp_pos.ne',
            Real.log_mul (div_pos hp_pos hq_pos).ne' hZ_pos.ne', Real.log_exp]
        ring
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, P.sum_eq_one, one_mul]
  unfold regObj
  linarith

/-- **Lemma 7 (Unique KL-regularized Gibbs maximizer, Marklund–Infanger–Van Roy 2026).**
For any `Q : FinProb Pol`, `fHat : Pol → ℝ`, `lam : ℝ`, and `P ≪ Q`:
1. `g_λ(P) ≤ g_λ(P̂_{Q,λ})`, and
2. `g_λ(P) = g_λ(P̂_{Q,λ}) ↔ P = P̂_{Q,λ}`. -/
theorem lemma7_gibbs_unique_maximizer (Q : FinProb Pol) (fHat : Pol → ℝ) (lam : ℝ)
    (P : FinProb Pol) (habs : AbsCont P Q) :
    regObj Q fHat lam P ≤ regObj Q fHat lam (gibbsPolicy Q fHat lam) ∧
    (regObj Q fHat lam P = regObj Q fHat lam (gibbsPolicy Q fHat lam) ↔
      P = gibbsPolicy Q fHat lam) := by
  have habs_gibbs : AbsCont (gibbsPolicy Q fHat lam) Q := by
    intro π hq0; simp [gibbsPolicy, hq0]
  have habs_P_gibbs : AbsCont P (gibbsPolicy Q fHat lam) := by
    intro π hg0
    simp only [gibbsPolicy, div_eq_zero_iff, mul_eq_zero] at hg0
    rcases hg0 with (hq0 | hexp0) | hZ0
    · exact habs π hq0
    · exact absurd hexp0 (Real.exp_pos _).ne'
    · exact absurd hZ0 (gibbsZ_pos Q fHat lam).ne'
  have h1 := regObj_eq_logZ_sub_klDiv Q fHat lam P habs
  have h2 := regObj_eq_logZ_sub_klDiv Q fHat lam (gibbsPolicy Q fHat lam) habs_gibbs
  have hkl0 : klDiv (gibbsPolicy Q fHat lam) (gibbsPolicy Q fHat lam) = 0 :=
    (klDiv_eq_zero_iff (fun _ h => h)).mpr rfl
  rw [hkl0, sub_zero] at h2
  have hnn := klDiv_nonneg habs_P_gibbs
  constructor
  · linarith
  · constructor
    · intro heq
      have hklP : klDiv P (gibbsPolicy Q fHat lam) = 0 := by linarith
      exact (klDiv_eq_zero_iff habs_P_gibbs).mp hklP
    · rintro rfl; rfl

/-- **Lemma 8 (First derivative of Gibbs policy at `λ = 0`, Marklund–Infanger–Van Roy 2026).** -/
theorem lemma8_gibbs_deriv_zero (Q : FinProb Pol) (fHat : Pol → ℝ) (π : Pol) :
    HasDerivAt (fun lam => (gibbsPolicy Q fHat lam).p π)
      (Q.p π * (fHat π - Q.expect fHat)) 0 := by
  have hnum : ∀ π' : Pol, HasDerivAt (fun lam => Q.p π' * Real.exp (lam * fHat π'))
      (Q.p π' * fHat π') 0 := by
    intro π'
    have h1 : HasDerivAt (fun lam => lam * fHat π') (1 * fHat π') 0 :=
      (hasDerivAt_id 0).mul_const (fHat π')
    have h2 : HasDerivAt (fun lam => Real.exp (lam * fHat π')) (Real.exp (0 * fHat π') * (1 * fHat π')) 0 :=
      h1.exp
    have h3 := h2.const_mul (Q.p π')
    simpa [mul_assoc] using h3
  have hZ : HasDerivAt (fun lam => gibbsZ Q fHat lam) (Q.expect fHat) 0 := by
    unfold gibbsZ FinProb.expect
    have hsum : HasDerivAt (fun lam => ∑ π' ∈ (univ : Finset Pol), Q.p π' * Real.exp (lam * fHat π'))
        (∑ π' ∈ (univ : Finset Pol), Q.p π' * fHat π') 0 :=
      HasDerivAt.fun_sum fun π' _ => hnum π'
    exact hsum
  have hdiv := (hnum π).div hZ (by rw [gibbsZ_zero]; exact one_ne_zero)
  simp only [gibbsPolicy]
  convert hdiv using 1
  rw [gibbsZ_zero]
  simp only [zero_mul, Real.exp_zero, mul_one, one_pow, div_one]
  ring

end Gibbs

/-! ## 2. Independent Noise & Regularized Value Derivative (Def 2, Lemmas 9–10, Cor 5) -/

section GoldilocksCore

variable {Ω O Pol : Type*} [Fintype Ω] [Fintype O] [Fintype Pol]

/-- Expected reward of policy `π` in state `ω` under reward function `r`. -/
def policyReward (ρ : Ω → Pol → FinProb O) (r : Ω → O → ℝ) (ω : Ω) (π : Pol) : ℝ :=
  ∑ o, (ρ ω π).p o * r ω o

/-- Regularized expected value `V̂_{Q,λ} = E[E_{π ~ P̂_{Q,λ}}[f*(π)]]`. -/
noncomputable def regValue (P : FinProb Ω) (ρ : Ω → Pol → FinProb O)
    (rStar rHat : Ω → O → ℝ) (Q : FinProb Pol) (lam : ℝ) : ℝ :=
  P.expect fun ω =>
    (gibbsPolicy Q (policyReward ρ rHat ω) lam).expect (policyReward ρ rStar ω)

/-- **Definition 2 (Independent noise with scaling `k > 0` and shift `m`).**
Captures `r̂(o) = k r*(o) + w(o) + v(o) r*(o) + m` with `(v, w) ⊥ (r*, ρ*)` and `E[v] = E[w] = 0`
via the exact zero-mean-noise orthogonality condition used in Lemma 9 and Corollary 5. -/
structure HasIndepNoise (P : FinProb Ω) (ρ : Ω → Pol → FinProb O)
    (rStar rHat : Ω → O → ℝ) (k m : ℝ) : Prop where
  k_pos : 0 < k
  orth : ∀ (π₁ π₂ : Pol),
    P.expect (fun ω => policyReward ρ rHat ω π₁ * policyReward ρ rStar ω π₂) =
      k * P.expect (fun ω => policyReward ρ rStar ω π₁ * policyReward ρ rStar ω π₂) +
      m * P.expect (fun ω => policyReward ρ rStar ω π₂)

/-- **Lemma 9 (Marklund–Infanger–Van Roy 2026).**
Under independent noise with scaling `k > 0` and shift `m`,
`E[(Q^T f̂)(Q^T f*)] = k E[(Q^T f*)²] + m E[Q^T f*]`. -/
theorem lemma9_indep_noise_quad (P : FinProb Ω) (ρ : Ω → Pol → FinProb O)
    (rStar rHat : Ω → O → ℝ) (k m : ℝ)
    (hn : HasIndepNoise P ρ rStar rHat k m) (Q : FinProb Pol) :
    P.expect (fun ω => Q.expect (policyReward ρ rHat ω) * Q.expect (policyReward ρ rStar ω)) =
      k * P.expect (fun ω => (Q.expect (policyReward ρ rStar ω)) ^ 2) +
      m * P.expect (fun ω => Q.expect (policyReward ρ rStar ω)) := by
  have hexpand : ∀ (g : Ω → Pol → ℝ),
      P.expect (fun ω => Q.expect (g ω) * Q.expect (policyReward ρ rStar ω)) =
      ∑ π₁ : Pol, ∑ π₂ : Pol, Q.p π₁ * Q.p π₂ *
        P.expect (fun ω => g ω π₁ * policyReward ρ rStar ω π₂) := by
    intro g
    unfold FinProb.expect
    calc ∑ ω, P.p ω * ((∑ π₁, Q.p π₁ * g ω π₁) * ∑ π₂, Q.p π₂ * policyReward ρ rStar ω π₂)
        = ∑ ω, ∑ π₁, ∑ π₂, P.p ω * (Q.p π₁ * Q.p π₂ * (g ω π₁ * policyReward ρ rStar ω π₂)) := by
            refine sum_congr rfl fun ω _ => ?_
            rw [sum_mul, mul_sum]
            refine sum_congr rfl fun π₁ _ => ?_
            rw [mul_sum, mul_sum]
            refine sum_congr rfl fun π₂ _ => by ring
      _ = ∑ π₁, ∑ π₂, Q.p π₁ * Q.p π₂ * ∑ ω, P.p ω * (g ω π₁ * policyReward ρ rStar ω π₂) := by
            rw [sum_comm]
            refine sum_congr rfl fun π₁ _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun π₂ _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun ω _ => by ring
  rw [hexpand (policyReward ρ rHat)]
  simp_rw [hn.orth, mul_add, sum_add_distrib]
  have hsq : P.expect (fun ω => (Q.expect (policyReward ρ rStar ω)) ^ 2) =
      ∑ π₁ : Pol, ∑ π₂ : Pol, Q.p π₁ * Q.p π₂ *
        P.expect (fun ω => policyReward ρ rStar ω π₁ * policyReward ρ rStar ω π₂) := by
    simpa only [sq] using hexpand (policyReward ρ rStar)
  have hlin : P.expect (fun ω => Q.expect (policyReward ρ rStar ω)) =
      ∑ π₁ : Pol, ∑ π₂ : Pol, Q.p π₁ * Q.p π₂ * P.expect (fun ω => policyReward ρ rStar ω π₂) := by
    unfold FinProb.expect
    calc ∑ ω, P.p ω * ∑ π₂, Q.p π₂ * policyReward ρ rStar ω π₂
        = ∑ π₂, Q.p π₂ * ∑ ω, P.p ω * policyReward ρ rStar ω π₂ := by
            simp_rw [mul_sum]; rw [sum_comm]
            refine sum_congr rfl fun π₂ _ => sum_congr rfl fun ω _ => by ring
      _ = (∑ π₁, Q.p π₁) * ∑ π₂, Q.p π₂ * ∑ ω, P.p ω * policyReward ρ rStar ω π₂ := by
            rw [Q.sum_eq_one, one_mul]
      _ = ∑ π₁, ∑ π₂, Q.p π₁ * Q.p π₂ * ∑ ω, P.p ω * policyReward ρ rStar ω π₂ := by
            rw [sum_mul]; refine sum_congr rfl fun π₁ _ => ?_
            rw [mul_sum]; refine sum_congr rfl fun π₂ _ => by ring
  rw [hsq, hlin, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun π₁ _ => ?_; rw [mul_sum]; refine sum_congr rfl fun π₂ _ => by ring
  · refine sum_congr rfl fun π₁ _ => ?_; rw [mul_sum]; refine sum_congr rfl fun π₂ _ => by ring

/-- **Corollary 5 (Marklund–Infanger–Van Roy 2026).** -/
theorem corollary5_indep_noise_pointwise (P : FinProb Ω) (ρ : Ω → Pol → FinProb O)
    (rStar rHat : Ω → O → ℝ) (k m : ℝ)
    (hn : HasIndepNoise P ρ rStar rHat k m) (π : Pol) :
    P.expect (fun ω => policyReward ρ rHat ω π * policyReward ρ rStar ω π) =
      k * P.expect (fun ω => (policyReward ρ rStar ω π) ^ 2) +
      m * P.expect (fun ω => policyReward ρ rStar ω π) := by
  simpa only [sq] using hn.orth π π

/-- **Lemma 10 (Derivative of regularized value at `λ = 0`, Marklund–Infanger–Van Roy 2026).**
`d/dλ V̂_{Q,λ}|_{λ=0} = k · E[Var_{π ~ Q}(f*(π) | ρ*, r*)]`. -/
theorem lemma10_regValue_deriv_zero (P : FinProb Ω) (ρ : Ω → Pol → FinProb O)
    (rStar rHat : Ω → O → ℝ) (k m : ℝ)
    (hn : HasIndepNoise P ρ rStar rHat k m) (Q : FinProb Pol) :
    HasDerivAt (regValue P ρ rStar rHat Q)
      (k * P.expect (fun ω => Q.variance (policyReward ρ rStar ω))) 0 := by
  have hderiv : HasDerivAt (regValue P ρ rStar rHat Q)
      (P.expect fun ω => ∑ π : Pol,
        Q.p π * (policyReward ρ rHat ω π - Q.expect (policyReward ρ rHat ω)) *
          policyReward ρ rStar ω π) 0 := by
    unfold regValue FinProb.expect
    refine HasDerivAt.fun_sum fun ω _ => ?_
    refine (HasDerivAt.fun_sum fun π _ => ?_).const_mul (P.p ω)
    exact (lemma8_gibbs_deriv_zero Q (policyReward ρ rHat ω) π).mul_const (policyReward ρ rStar ω π)
  -- Simplify the derivative using Corollary 5 and Lemma 9
  have heq : (P.expect fun ω => ∑ π : Pol,
        Q.p π * (policyReward ρ rHat ω π - Q.expect (policyReward ρ rHat ω)) *
          policyReward ρ rStar ω π) =
      k * P.expect (fun ω => Q.variance (policyReward ρ rStar ω)) := by
    have hsplit : (P.expect fun ω => ∑ π : Pol,
        Q.p π * (policyReward ρ rHat ω π - Q.expect (policyReward ρ rHat ω)) *
          policyReward ρ rStar ω π) =
        (∑ π : Pol, Q.p π * P.expect (fun ω => policyReward ρ rHat ω π * policyReward ρ rStar ω π)) -
        P.expect (fun ω => Q.expect (policyReward ρ rHat ω) * Q.expect (policyReward ρ rStar ω)) := by
      unfold FinProb.expect
      have hsub : ∀ ω, ∑ π : Pol,
          Q.p π * (policyReward ρ rHat ω π - Q.expect (policyReward ρ rHat ω)) * policyReward ρ rStar ω π =
          (∑ π : Pol, Q.p π * (policyReward ρ rHat ω π * policyReward ρ rStar ω π)) -
          (∑ π : Pol, Q.p π * policyReward ρ rHat ω π) * (∑ π : Pol, Q.p π * policyReward ρ rStar ω π) := by
        intro ω
        have : ∀ π, Q.p π * (policyReward ρ rHat ω π - Q.expect (policyReward ρ rHat ω)) * policyReward ρ rStar ω π =
            Q.p π * (policyReward ρ rHat ω π * policyReward ρ rStar ω π) -
            Q.expect (policyReward ρ rHat ω) * (Q.p π * policyReward ρ rStar ω π) := fun π => by ring
        simp_rw [this, sum_sub_distrib, ← mul_sum]; rfl
      unfold FinProb.expect at hsub
      simp_rw [hsub, mul_sub, sum_sub_distrib]
      congr 1
      simp_rw [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun π _ => sum_congr rfl fun ω _ => by ring
    rw [hsplit]
    simp_rw [corollary5_indep_noise_pointwise P ρ rStar rHat k m hn]
    rw [lemma9_indep_noise_quad P ρ rStar rHat k m hn Q]
    -- Collapse into k * E[Var_Q(f*)]
    have hvar : P.expect (fun ω => Q.variance (policyReward ρ rStar ω)) =
        (∑ π : Pol, Q.p π * P.expect (fun ω => (policyReward ρ rStar ω π) ^ 2)) -
        P.expect (fun ω => (Q.expect (policyReward ρ rStar ω)) ^ 2) := by
      have hv : ∀ ω, Q.variance (policyReward ρ rStar ω) =
          Q.expect (fun π => (policyReward ρ rStar ω π) ^ 2) -
          (Q.expect (policyReward ρ rStar ω)) ^ 2 := fun ω => by
        linarith [Q.expect_sq_eq_mean_sq_add_variance (policyReward ρ rStar ω)]
      simp_rw [hv, P.expect_sub]
      congr 1
      unfold FinProb.expect
      simp_rw [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun π _ => sum_congr rfl fun ω _ => by ring
    have hlin : (∑ π : Pol, Q.p π * P.expect (fun ω => policyReward ρ rStar ω π)) =
        P.expect (fun ω => Q.expect (policyReward ρ rStar ω)) := by
      unfold FinProb.expect
      simp_rw [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun ω _ => sum_congr rfl fun π _ => by ring
    simp_rw [mul_add, sum_add_distrib]
    have hk1 : (∑ π : Pol, Q.p π * (k * P.expect (fun ω => (policyReward ρ rStar ω π) ^ 2))) =
        k * ∑ π : Pol, Q.p π * P.expect (fun ω => (policyReward ρ rStar ω π) ^ 2) := by
      rw [mul_sum]; refine sum_congr rfl fun π _ => by ring
    have hm1 : (∑ π : Pol, Q.p π * (m * P.expect (fun ω => policyReward ρ rStar ω π))) =
        m * ∑ π : Pol, Q.p π * P.expect (fun ω => policyReward ρ rStar ω π) := by
      rw [mul_sum]; refine sum_congr rfl fun π _ => by ring
    rw [hk1, hm1, hlin, hvar]
    ring
  rwa [heq] at hderiv

end GoldilocksCore

/-! ## 3. Discrete Binary-Erasure Proxy & Theorem 3 (Goldilocks' Law) -/

section GoldilocksTheorem

variable {Ω O Pol V : Type*}
  [Fintype Ω] [Fintype O] [DecidableEq O]
  [Fintype Pol] [DecidableEq Pol]
  [Fintype V] [DecidableEq V]

/-- Bernoulli distribution on `Bool` with `P(true) = ε`. -/
def bernBool (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : FinProb Bool where
  p b := if b then ε else 1 - ε
  nonneg b := by cases b <;> simp <;> linarith
  sum_eq_one := by simp

/-- Binary-erasure channel `Option (O → V)`: reveals `r*` with probability `ε` and erases to `none` otherwise. -/
def erasureProxy (rStar : Ω → O → V) : Ω × Bool → Option (O → V) :=
  fun ωb => if ωb.2 then some (rStar ωb.1) else none

/-- Decoded real reward of the binary-erasure proxy: `r*` when revealed, `0` when erased. -/
def erasureProxyVal (rStar : Ω → O → V) (val : V → ℝ) : Ω × Bool → O → ℝ :=
  fun ωb o => if ωb.2 then val (rStar ωb.1 o) else 0

/-- Mutual information of the binary-erasure channel is at most `ε · H(r*)`. -/
theorem mutualInfo_erasureProxy_le (P : FinProb Ω) (rStar : Ω → O → V)
    (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    mutualInfo (FinProb.prod P (bernBool ε h0 h1)) (rStar ∘ Prod.fst) (erasureProxy rStar) ≤
      ε * shannonEntropy (P.map rStar) := by
  set Pε := FinProb.prod P (bernBool ε h0 h1)
  set X : Ω × Bool → (O → V) := rStar ∘ Prod.fst
  set Y : Ω × Bool → Option (O → V) := erasureProxy rStar
  set PX := P.map rStar
  -- Compute exact marginals and joint of (X, Y) under Pε
  have hPX : Pε.map X = PX := by
    ext f
    simp only [Pε, X, PX, FinProb.map, FinProb.prod, bernBool, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    simp only [Function.comp_apply, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    by_cases h : rStar ω = f <;> simp [h] <;> ring
  have hPY_some : ∀ f, (Pε.map Y).p (some f) = ε * PX.p f := by
    intro f
    simp only [Pε, Y, PX, erasureProxy, FinProb.map, FinProb.prod, bernBool, sum_filter, Fintype.sum_prod_type]
    rw [mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, reduceCtorEq]
    by_cases h : rStar ω = f <;> simp [h] <;> ring
  have hPY_none : (Pε.map Y).p none = 1 - ε := by
    simp only [Pε, Y, erasureProxy, FinProb.map, FinProb.prod, bernBool, sum_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, reduceCtorEq, zero_add]
    rw [← sum_mul, P.sum_eq_one, one_mul]
  have hPXY_some : ∀ f g, (Pε.map (fun ωb => (X ωb, Y ωb))).p (f, some g) =
      if f = g then ε * PX.p f else 0 := by
    intro f g
    simp only [Pε, X, Y, PX, erasureProxy, FinProb.map, FinProb.prod, bernBool, sum_filter, Fintype.sum_prod_type]
    by_cases hfg : f = g
    · subst hfg
      simp only [↓reduceIte, mul_sum]
      refine sum_congr rfl fun ω _ => ?_
      simp only [Function.comp_apply, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
                 Prod.mk.injEq, Option.some.injEq, reduceCtorEq, and_false, add_zero]
      by_cases h : rStar ω = f <;> simp [h] <;> ring
    · simp only [hfg, ↓reduceIte]
      refine sum_eq_zero fun ω _ => ?_
      simp only [Function.comp_apply, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
                 Prod.mk.injEq, Option.some.injEq, reduceCtorEq, and_false, add_zero]
      split_ifs with h
      · exact absurd (h.1.symm.trans h.2) hfg
      · rfl
  have hPXY_none : ∀ f, (Pε.map (fun ωb => (X ωb, Y ωb))).p (f, none) = (1 - ε) * PX.p f := by
    intro f
    simp only [Pε, X, Y, PX, erasureProxy, FinProb.map, FinProb.prod, bernBool, sum_filter, Fintype.sum_prod_type]
    rw [mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    simp only [Function.comp_apply, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
               Prod.mk.injEq, reduceCtorEq, and_false, and_true, zero_add]
    by_cases h : rStar ω = f <;> simp [h] <;> ring
  -- Evaluate mutualInfo Pε X Y = ε * H(PX)
  unfold mutualInfo klDiv shannonEntropy
  rw [Fintype.sum_prod_type]
  have hopt : ∀ f : O → V,
      ∑ y : Option (O → V), klTerm ((Pε.map (fun ωb => (X ωb, Y ωb))).p (f, y))
        ((FinProb.prod (Pε.map X) (Pε.map Y)).p (f, y)) =
      if PX.p f = 0 then 0 else - (ε * (PX.p f * Real.log (PX.p f))) := by
    intro f
    rw [Fintype.sum_option]
    -- none term is 0 since PXY(f, none) = PX(f) * PY(none)
    have hnone : klTerm ((Pε.map (fun ωb => (X ωb, Y ωb))).p (f, none))
        ((FinProb.prod (Pε.map X) (Pε.map Y)).p (f, none)) = 0 := by
      simp only [FinProb.prod, hPX, hPXY_none f, hPY_none]
      unfold klTerm
      split_ifs with h
      · rfl
      · rw [mul_comm (1 - ε) (PX.p f), div_self (by rwa [mul_comm]), Real.log_one, mul_zero]
    -- some g sum collapses to g = f
    have hsome : (∑ g : O → V, klTerm ((Pε.map (fun ωb => (X ωb, Y ωb))).p (f, some g))
        ((FinProb.prod (Pε.map X) (Pε.map Y)).p (f, some g))) =
        if PX.p f = 0 then 0 else -(ε * (PX.p f * Real.log (PX.p f))) := by
      rw [Fintype.sum_eq_single f]
      · simp only [FinProb.prod, hPX, hPXY_some f f, ↓reduceIte, hPY_some f]
        unfold klTerm
        by_cases hpf : PX.p f = 0
        · simp [hpf]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hpf)]
          by_cases hε0 : ε = 0
          · simp [hε0]
          · have hε_pos : 0 < ε := lt_of_le_of_ne h0 (Ne.symm hε0)
            have hpf_pos : 0 < PX.p f := lt_of_le_of_ne (PX.nonneg f) (Ne.symm hpf)
            rw [ite_eq_right_iff.mpr (fun h => absurd h (mul_ne_zero hε0 hpf))]
            have hdiv : ε * PX.p f / (PX.p f * (ε * PX.p f)) = (PX.p f)⁻¹ := by
              field_simp [hε_pos.ne', hpf_pos.ne']
            rw [hdiv, Real.log_inv]; ring
      · intro g hgf
        simp only [hPXY_some f g, Ne.symm hgf, ↓reduceIte, klTerm_zero_left]
    rw [hnone, zero_add, hsome]
  simp_rw [hopt]
  have heq : (∑ f : O → V, if PX.p f = 0 then (0 : ℝ) else -(ε * (PX.p f * Real.log (PX.p f)))) =
      ε * -∑ f : O → V, if PX.p f = 0 then 0 else PX.p f * Real.log (PX.p f) := by
    rw [mul_neg, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun f _ => ?_
    split_ifs <;> ring
  linarith

/-- The binary-erasure proxy satisfies `HasIndepNoise` with `k = ε > 0` and `m = 0`. -/
theorem hasIndepNoise_erasureProxy (P : FinProb Ω) (ρ : Ω → Pol → FinProb O)
    (rStar : Ω → O → V) (val : V → ℝ)
    (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    HasIndepNoise (FinProb.prod P (bernBool ε h0.le h1))
      (fun ωb => ρ ωb.1)
      (fun ωb o => val (rStar ωb.1 o))
      (erasureProxyVal rStar val) ε 0 where
  k_pos := h0
  orth := fun π₁ π₂ => by
    simp only [zero_mul, add_zero]
    unfold FinProb.expect FinProb.prod bernBool policyReward erasureProxyVal
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_zero, sum_const_zero,
               zero_mul, add_zero]
    ring

/-- **Theorem 3 (Goldilocks' Law, Marklund–Infanger–Van Roy 2026).**
For any information budget `K > 0`, if with positive probability some policies in the support
of `P₀` have strictly different true expected rewards, then there exist `ε ∈ (0, 1]` and `λ > 0`
such that the discrete binary-erasure proxy `r̂_ε` satisfies `I(r*; r̂_ε) ≤ K` and
`V̂_{P₀, λ} > V₀`. -/
theorem theorem3_goldilocks_law (P : FinProb Ω) (ρ : Ω → Pol → FinProb O)
    (rStar : Ω → O → V) (val : V → ℝ) (P₀ : FinProb Pol)
    (K : ℝ) (hK : 0 < K)
    (hvar_pos : 0 < P.expect fun ω => P₀.variance (policyReward ρ (fun ω' o => val (rStar ω' o)) ω)) :
    ∃ (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (lam : ℝ),
      0 < lam ∧
      mutualInfo (FinProb.prod P (bernBool ε hε0.le hε1)) (rStar ∘ Prod.fst) (erasureProxy rStar) ≤ K ∧
      regValue (FinProb.prod P (bernBool ε hε0.le hε1))
        (fun ωb => ρ ωb.1) (fun ωb o => val (rStar ωb.1 o)) (erasureProxyVal rStar val) P₀ 0 <
      regValue (FinProb.prod P (bernBool ε hε0.le hε1))
        (fun ωb => ρ ωb.1) (fun ωb o => val (rStar ωb.1 o)) (erasureProxyVal rStar val) P₀ lam := by
  set H := shannonEntropy (P.map rStar)
  have hH_nn : 0 ≤ H := shannonEntropy_nonneg (P.map rStar)
  set ε := min 1 (K / (H + 1))
  have hε0 : 0 < ε := lt_min one_pos (div_pos hK (by linarith))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hMI : mutualInfo (FinProb.prod P (bernBool ε hε0.le hε1))
      (rStar ∘ Prod.fst) (erasureProxy rStar) ≤ K := by
    have h1 := mutualInfo_erasureProxy_le P rStar ε hε0.le hε1
    have h2 : ε ≤ K / (H + 1) := min_le_right _ _
    have h3 : ε * H ≤ K / (H + 1) * H := mul_le_mul_of_nonneg_right h2 hH_nn
    have h4 : K / (H + 1) * H ≤ K := by
      have hH1 : 0 < H + 1 := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hH1]
      nlinarith
    linarith
  -- Apply Lemma 10 to get positive derivative at λ = 0
  set Pε := FinProb.prod P (bernBool ε hε0.le hε1)
  have hn := hasIndepNoise_erasureProxy P ρ rStar val ε hε0 hε1
  have hderiv := lemma10_regValue_deriv_zero Pε (fun ωb => ρ ωb.1)
    (fun ωb o => val (rStar ωb.1 o)) (erasureProxyVal rStar val) ε 0 hn P₀
  have hvar_eq : Pε.expect (fun ωb => P₀.variance (policyReward (fun ωb => ρ ωb.1) (fun ωb o => val (rStar ωb.1 o)) ωb)) =
      P.expect (fun ω => P₀.variance (policyReward ρ (fun ω' o => val (rStar ω' o)) ω)) := by
    unfold Pε FinProb.expect FinProb.prod bernBool
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    have hrew : ∀ b : Bool, policyReward (fun ωb => ρ ωb.1) (fun ωb o => val (rStar ωb.1 o)) (ω, b) =
        policyReward ρ (fun ω' o => val (rStar ω' o)) ω := fun _ => rfl
    simp_rw [hrew]
    ring
  rw [hvar_eq] at hderiv
  set D := ε * P.expect (fun ω => P₀.variance (policyReward ρ (fun ω' o => val (rStar ω' o)) ω))
  have hD_pos : 0 < D := mul_pos hε0 hvar_pos
  have htend := hderiv.tendsto_slope_zero_right
  have hev := (tendsto_order.mp htend).1 (D / 2) (by linarith)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hball⟩ := hev
  refine ⟨ε, hε0, hε1, δ / 2, by linarith, hMI, ?_⟩
  have hpos : (0 : ℝ) < δ / 2 := by linarith
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 := by
    refine ⟨?_, hpos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
    linarith
  have hslope := hball hmem
  simp only [Set.mem_ofPred_eq, smul_eq_mul, zero_add] at hslope
  have hmul := mul_lt_mul_of_pos_left hslope hpos
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
  nlinarith

end GoldilocksTheorem

end ConsequentialistCatastrophe
