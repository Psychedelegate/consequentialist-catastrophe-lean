import ConsequentialistCatastrophe.Goldilocks
import Mathlib.Analysis.Calculus.MeanValue

/-!
# ConsequentialistCatastrophe.Extensions

Novel mathematical extensions strengthening and repairing Marklund, Infanger, & Van Roy (2026),
*"Consequentialist Objectives and Catastrophe"* (arXiv:2603.15017v3):

* **Extension 1A** (`extension1A_exact_lemma3_spec_complexity`, `extension1A_dominates_theorem1`):
  Replaces `V̄ + σ̄/2` in Theorem 1 with the exact Lemma-3 bound `μ_+(V̄, σ̄) = (V̄ + √(V̄² + σ̄²)) / 2`.
  This repairs the omitted `V̄ ≥ 0` gap (valid for all `V̄ ∈ [-1, 1]`) and strictly sharpens
  Theorem 1 whenever `V̄ > 0` and `σ̄ > 0`.
* **Extension 1B** (`extension1B_affine_spec_complexity`, `extension1B_positive_when_above_mean`):
  Applies the lossless affine normalization `u*(o) = (r*(o) + 1) / 2 ∈ [0, 1]` instead of
  clamping negative rewards via `max(r*, 0)`, proving
  `(1 / p'_att) * d_KL(Bern((V† + 1) / 2) ‖ Bern((V̄ + 1) / 2)) ≤ I(r*; r̂)`
  for all `V̄ ≤ V† ≤ V̂` across `(-1, 1)` with zero `σ̄/2` variance slack.
* **Extension 2** (`extension2_quantitative_goldilocks`, `extension2_quantitative_goldilocks_at_one`):
  Proves a global, non-asymptotic quantitative Goldilocks' Law for all `λ ≥ 0`:
  `V̂_{P₀, λ} - V₀ ≥ ε * ((1 - exp(-4λ)) / 4) * E[Var_{P₀}(f*)]`,
  yielding at `λ = 1` an explicit positive value gain `≥ (ε / 8) * E[Var_{P₀}(f*)]`
  with `I(r*; r̂_ε) ≤ K`.
-/

open scoped BigOperators
open Finset

namespace ConsequentialistCatastrophe

/-! ## Extension 1A: Exact Lemma-3 Specification Complexity (Repairs `V̄ < 0` & Sharpens Theorem 1) -/

/-- Exact Lemma-3 upper bound `μ_+(μ, σ) = (μ + √(μ² + σ²)) / 2`. -/
noncomputable def exactPosUpper (μ σ : ℝ) : ℝ :=
  (μ + Real.sqrt (μ ^ 2 + σ ^ 2)) / 2

theorem exactPosUpper_le_linear {μ σ : ℝ} (hμ : 0 ≤ μ) (hσ : 0 ≤ σ) :
    exactPosUpper μ σ ≤ μ + σ / 2 := by
  unfold exactPosUpper
  have hsq : μ ^ 2 + σ ^ 2 ≤ (μ + σ) ^ 2 := by nlinarith
  have hrt : Real.sqrt (μ ^ 2 + σ ^ 2) ≤ μ + σ := by
    calc Real.sqrt (μ ^ 2 + σ ^ 2) ≤ Real.sqrt ((μ + σ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = μ + σ := Real.sqrt_sq (by linarith)
  linarith

theorem exactPosUpper_lt_linear {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    exactPosUpper μ σ < μ + σ / 2 := by
  unfold exactPosUpper
  have hsq : μ ^ 2 + σ ^ 2 < (μ + σ) ^ 2 := by nlinarith
  have hrt : Real.sqrt (μ ^ 2 + σ ^ 2) < μ + σ := by
    calc Real.sqrt (μ ^ 2 + σ ^ 2) < Real.sqrt ((μ + σ) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hsq
      _ = μ + σ := Real.sqrt_sq (by linarith)
  linarith

/-- **Extension 1A (Exact Lemma-3 Specification Complexity).**
Valid for **all** `V̄ ∈ [-1, 1]` (no `0 ≤ V̄` assumption required) and strictly tighter than
Theorem 1 whenever `V̄ > 0` and `σ̄ > 0`. -/
theorem extension1A_exact_lemma3_spec_complexity {Ω O Pol E V R : Type*}
    [Fintype Ω] [Fintype O] [DecidableEq O] [Nonempty O]
    [Fintype Pol] [DecidableEq Pol] [Nonempty Pol]
    [Fintype E] [DecidableEq E]
    [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R]
    (M : ConseqModel Ω O Pol E V R) (Q₀ : FinProb V) (hiid : M.IsIIDReward Q₀)
    (Vdagger : ℝ)
    (hq_pos : 0 < M.primordialPosMean Q₀)
    (hupper_lt : exactPosUpper (M.primordialMean Q₀) (M.primordialStd Q₀) < 1)
    (hVd_ge : exactPosUpper (M.primordialMean Q₀) (M.primordialStd Q₀) ≤ Vdagger)
    (hV_ge : Vdagger ≤ M.proxyValue) :
    (1 / M.maxAttainability) *
      bernKL Vdagger (exactPosUpper (M.primordialMean Q₀) (M.primordialStd Q₀)) ≤
      mutualInfo M.P M.rStar M.rHat := by
  have hlem3 : M.primordialPosMean Q₀ ≤ exactPosUpper (M.primordialMean Q₀) (M.primordialStd Q₀) := by
    unfold exactPosUpper ConseqModel.primordialPosMean ConseqModel.primordialMean ConseqModel.primordialStd
    rw [Real.sq_sqrt (Q₀.variance_nonneg M.val)]
    exact lemma3_posPart_le_mean_variance Q₀ M.val
  have hq1 : M.primordialPosMean Q₀ < 1 := lt_of_le_of_lt hlem3 hupper_lt
  have hcor1 := M.corollary1_general_spec_complexity Q₀ hiid (le_trans hlem3 (le_trans hVd_ge hV_ge)) hq_pos hq1
  have hupper_pos : 0 < exactPosUpper (M.primordialMean Q₀) (M.primordialStd Q₀) :=
    lt_of_lt_of_le hq_pos hlem3
  have hanti := bernKL_anti_right hq_pos hlem3 (le_trans hVd_ge hV_ge) (M.valueOf_le_one M.rHatVal) hupper_lt
  have hmono := bernKL_mono_left hupper_pos hupper_lt hVd_ge hV_ge (M.valueOf_le_one M.rHatVal)
  have hpos : 0 ≤ 1 / M.maxAttainability := by positivity [M.maxAttainability_pos]
  exact le_trans (mul_le_mul_of_nonneg_left (le_trans hmono hanti) hpos) hcor1

/-- Extension 1A dominates Theorem 1 wherever Theorem 1 applies. -/
theorem extension1A_dominates_theorem1 {μ σ Vdagger : ℝ}
    (hμ : 0 ≤ μ) (hσ : 0 ≤ σ) (hpos : 0 < exactPosUpper μ σ)
    (hVd_ge : μ + σ / 2 ≤ Vdagger) (hVd_le : Vdagger ≤ 1) (hupper_lt : μ + σ / 2 < 1) :
    bernKL Vdagger (μ + σ / 2) ≤ bernKL Vdagger (exactPosUpper μ σ) :=
  bernKL_anti_right hpos (exactPosUpper_le_linear hμ hσ) hVd_ge hVd_le hupper_lt

/-! ## Extension 1B: Clamping-Free Affine-Rescaled Specification Complexity -/

/-- **Extension 1B (Clamping-Free Affine-Rescaled Specification Complexity).**
Using the lossless affine map `u*(o) = (r*(o) + 1) / 2 ∈ [0, 1]` instead of clamping negative
rewards to `0` eliminates both the `0 ≤ V̄` restriction and the `σ̄ / 2` variance slack:
for **every** `-1 < V̄ ≤ V† ≤ V̂`,
`(1 / p'_att) * d_KL(Bern((V† + 1) / 2) ‖ Bern((V̄ + 1) / 2)) ≤ I(r*; r̂)`. -/
theorem extension1B_affine_spec_complexity {Ω O Pol E V R : Type*}
    [Fintype Ω] [Fintype O] [DecidableEq O] [Nonempty O]
    [Fintype Pol] [DecidableEq Pol] [Nonempty Pol]
    [Fintype E] [DecidableEq E]
    [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R]
    (M : ConseqModel Ω O Pol E V R) (Q₀ : FinProb V) (hiid : M.IsIIDReward Q₀)
    (Vdagger : ℝ)
    (hmean_gt : -1 < M.primordialMean Q₀)
    (hmean_lt : M.primordialMean Q₀ < 1)
    (hVd_ge : M.primordialMean Q₀ ≤ Vdagger)
    (hV_ge : Vdagger ≤ M.proxyValue) :
    (1 / M.maxAttainability) *
      bernKL ((Vdagger + 1) / 2) ((M.primordialMean Q₀ + 1) / 2) ≤
      mutualInfo M.P M.rStar M.rHat := by
  let φ : V → ℝ := fun v => (M.val v + 1) / 2
  have hφ0 : ∀ v, 0 ≤ φ v := fun v => by dsimp only [φ]; linarith [M.val_ge v]
  have hφ1 : ∀ v, φ v ≤ 1 := fun v => by dsimp only [φ]; linarith [M.val_le v]
  have hQφ : Q₀.expect φ = (M.primordialMean Q₀ + 1) / 2 := by
    have : φ = fun v => (1 / 2 : ℝ) * (M.val v + 1) := by funext v; dsimp [φ]; ring
    rw [this, Q₀.expect_smul, Q₀.expect_add, Q₀.expect_const]
    unfold ConseqModel.primordialMean; ring
  have hq0 : 0 < Q₀.expect φ := by rw [hQφ]; linarith
  have hq1 : Q₀.expect φ < 1 := by rw [hQφ]; linarith
  obtain ⟨hcoh, hdom⟩ := M.lemma6_coherent_projection
  have hmaster := M.master_coherent_spec_complexity Q₀ hiid M.coherentProj φ hφ0 hφ1 hq0 hq1
  rw [hQφ] at hmaster
  have hfl := M.lemma5_coherent_frontloading M.coherentProj hcoh
  have hw_sum : ∑ t : Fin (Fintype.card O),
      frontloadWeights (Fintype.card O) M.maxAttainability t = 1 :=
    frontloadWeights_sum_eq_one M.maxAttainability_pos M.card_mul_maxAttainability_ge_one
  have hle_sum : (M.valueOf M.coherentProj + 1) / 2 ≤
      ∑ t : Fin (Fintype.card O),
        frontloadWeights (Fintype.card O) M.maxAttainability t *
          M.P.expect (fun ω => φ (M.rStar ω (descRanking (M.coherentProj (M.rHat ω)) t))) := by
    have hlin : (∑ t : Fin (Fintype.card O),
        frontloadWeights (Fintype.card O) M.maxAttainability t *
          M.P.expect (fun ω => φ (M.rStar ω (descRanking (M.coherentProj (M.rHat ω)) t)))) =
        ((M.P.expect fun ω => ∑ t : Fin (Fintype.card O),
            frontloadWeights (Fintype.card O) M.maxAttainability t *
              M.val (M.rStar ω (descRanking (M.coherentProj (M.rHat ω)) t))) + 1) / 2 := by
      have h1 : ∀ t : Fin (Fintype.card O),
          M.P.expect (fun ω => φ (M.rStar ω (descRanking (M.coherentProj (M.rHat ω)) t))) =
          (M.P.expect (fun ω => M.val (M.rStar ω (descRanking (M.coherentProj (M.rHat ω)) t))) + 1) / 2 := by
        intro t
        have : (fun ω => φ (M.rStar ω (descRanking (M.coherentProj (M.rHat ω)) t))) =
            fun ω => (1 / 2 : ℝ) * (M.val (M.rStar ω (descRanking (M.coherentProj (M.rHat ω)) t)) + 1) := by
          funext ω; dsimp [φ]; ring
        rw [this, M.P.expect_smul, M.P.expect_add, M.P.expect_const]; ring
      simp_rw [h1]
      have h2 : ∑ t : Fin (Fintype.card O),
          frontloadWeights (Fintype.card O) M.maxAttainability t *
            ((M.P.expect (fun ω => M.val (M.rStar ω (descRanking (M.coherentProj (M.rHat ω)) t))) + 1) / 2) =
          ((∑ t : Fin (Fintype.card O),
              frontloadWeights (Fintype.card O) M.maxAttainability t *
                M.P.expect (fun ω => M.val (M.rStar ω (descRanking (M.coherentProj (M.rHat ω)) t)))) +
            ∑ t : Fin (Fintype.card O), frontloadWeights (Fintype.card O) M.maxAttainability t) / 2 := by
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun t _ => by ring
      rw [h2, hw_sum]
      congr 2
      unfold FinProb.expect
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => sum_congr rfl fun ω _ => by ring
    rw [hlin]; linarith
  have hsum_le1 : ∑ t : Fin (Fintype.card O),
      frontloadWeights (Fintype.card O) M.maxAttainability t *
        M.P.expect (fun ω => φ (M.rStar ω (descRanking (M.coherentProj (M.rHat ω)) t))) ≤ 1 := by
    calc ∑ t : Fin (Fintype.card O),
          frontloadWeights (Fintype.card O) M.maxAttainability t *
            M.P.expect (fun ω => φ (M.rStar ω (descRanking (M.coherentProj (M.rHat ω)) t)))
        ≤ ∑ t : Fin (Fintype.card O), frontloadWeights (Fintype.card O) M.maxAttainability t * 1 := by
            refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_
              (frontloadWeights_nonneg _ M.maxAttainability_pos t)
            calc M.P.expect (fun ω => φ (M.rStar ω (descRanking (M.coherentProj (M.rHat ω)) t)))
                ≤ M.P.expect (fun _ => 1) := M.P.expect_mono fun _ => hφ1 _
              _ = 1 := M.P.expect_const 1
      _ = 1 := by simp_rw [mul_one]; exact hw_sum
  have hVd_le_sum : (Vdagger + 1) / 2 ≤
      ∑ t : Fin (Fintype.card O),
        frontloadWeights (Fintype.card O) M.maxAttainability t *
          M.P.expect (fun ω => φ (M.rStar ω (descRanking (M.coherentProj (M.rHat ω)) t))) := by
    linarith [hV_ge, hdom, hle_sum]
  have hmono := bernKL_mono_left (by linarith : 0 < (M.primordialMean Q₀ + 1) / 2)
    (by linarith : (M.primordialMean Q₀ + 1) / 2 < 1)
    (by linarith : (M.primordialMean Q₀ + 1) / 2 ≤ (Vdagger + 1) / 2)
    hVd_le_sum hsum_le1
  have hpos : 0 ≤ 1 / M.maxAttainability := by positivity [M.maxAttainability_pos]
  exact le_trans (mul_le_mul_of_nonneg_left hmono hpos) hmaster

/-- Strictly positive Bernoulli KL whenever `p ≠ q` and `0 < q < 1`. -/
theorem bernKL_pos_of_ne {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hne : p ≠ q) : 0 < bernKL p q := by
  have hnn := bernKL_nonneg hp0 hp1 hq0 hq1
  refine lt_of_le_of_ne hnn fun h0 => hne ?_
  have h1 := klTerm_ge_sub hp0 hq0.le (fun h => absurd h hq0.ne')
  have h2 := klTerm_ge_sub (by linarith : 0 ≤ 1 - p) (by linarith : 0 ≤ 1 - q)
    (fun h => absurd h (by linarith : 1 - q ≠ 0))
  unfold bernKL at h0
  have heq : klTerm p q = p - q := by linarith
  exact (klTerm_eq_sub_iff hp0 hq0.le (fun h => absurd h hq0.ne')).mp heq

/-- Extension 1B yields a strictly positive information lower bound whenever `-1 < V̄ < V† ≤ 1`,
including regimes `V̄ < V† ≤ V̄_+` where Theorem 1 and Corollary 1 are vacuous. -/
theorem extension1B_positive_when_above_mean {p' Vbar Vdagger : ℝ}
    (hp' : 0 < p') (hVbar_gt : -1 < Vbar) (hVbar_lt : Vbar < Vdagger) (hVd_le : Vdagger ≤ 1) :
    0 < (1 / p') * bernKL ((Vdagger + 1) / 2) ((Vbar + 1) / 2) :=
  mul_pos (by positivity)
    (bernKL_pos_of_ne (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))

/-! ## Extension 2: Global Quantitative Goldilocks' Law -/

section QuantitativeGoldilocks

variable {Pol : Type*} [Fintype Pol]

/-- Exact derivative of the self-tilted Gibbs expectation `λ ↦ E_{P_λ}[f]` is `Var_{P_λ}(f)`. -/
theorem hasDerivAt_gibbs_expect_self (Q : FinProb Pol) (f : Pol → ℝ) (lam : ℝ) :
    HasDerivAt (fun t => (gibbsPolicy Q f t).expect f)
      ((gibbsPolicy Q f lam).variance f) lam := by
  have hZ_pos : 0 < gibbsZ Q f lam := gibbsZ_pos Q f lam
  have hnum : ∀ π : Pol, HasDerivAt (fun t => Q.p π * Real.exp (t * f π))
      (Q.p π * Real.exp (lam * f π) * f π) lam := by
    intro π
    have h1 : HasDerivAt (fun t => t * f π) (1 * f π) lam := (hasDerivAt_id lam).mul_const (f π)
    have h2 := h1.exp.const_mul (Q.p π)
    simpa [mul_assoc] using h2
  have hZ : HasDerivAt (fun t => gibbsZ Q f t)
      (∑ π : Pol, Q.p π * Real.exp (lam * f π) * f π) lam :=
    HasDerivAt.fun_sum fun π _ => hnum π
  have hp_deriv : ∀ π : Pol, HasDerivAt (fun t => (gibbsPolicy Q f t).p π)
      ((gibbsPolicy Q f lam).p π * (f π - (gibbsPolicy Q f lam).expect f)) lam := by
    intro π
    have hd := (hnum π).div hZ hZ_pos.ne'
    have hexp_eq : (gibbsPolicy Q f lam).expect f =
        (∑ π' : Pol, Q.p π' * Real.exp (lam * f π') * f π') / gibbsZ Q f lam := by
      unfold FinProb.expect gibbsPolicy
      rw [sum_div]; refine sum_congr rfl fun π' _ => by ring
    rw [hexp_eq]
    simp only [gibbsPolicy]
    convert hd using 1
    field_simp [hZ_pos.ne']
  have htot : HasDerivAt (fun t => (gibbsPolicy Q f t).expect f)
      (∑ π : Pol, (gibbsPolicy Q f lam).p π * (f π - (gibbsPolicy Q f lam).expect f) * f π) lam := by
    unfold FinProb.expect
    exact HasDerivAt.fun_sum fun π _ => (hp_deriv π).mul_const (f π)
  have hvar_eq : (∑ π : Pol, (gibbsPolicy Q f lam).p π * (f π - (gibbsPolicy Q f lam).expect f) * f π) =
      (gibbsPolicy Q f lam).variance f := by
    have hsq := (gibbsPolicy Q f lam).expect_sq_eq_mean_sq_add_variance f
    unfold FinProb.expect at hsq ⊢
    have h1 : ∀ π, (gibbsPolicy Q f lam).p π * (f π - ∑ x, (gibbsPolicy Q f lam).p x * f x) * f π =
        (gibbsPolicy Q f lam).p π * (f π) ^ 2 -
        (∑ x, (gibbsPolicy Q f lam).p x * f x) * ((gibbsPolicy Q f lam).p π * f π) := fun π => by ring
    simp_rw [h1, sum_sub_distrib, ← mul_sum]
    linarith
  rwa [hvar_eq] at htot

/-- Pairwise variance identity: `Var_P(f) = (1 / 2) ∑_{x, y} P(x) P(y) (f x - f y)²`. -/
theorem variance_eq_half_sum_sq_diff (P : FinProb Pol) (f : Pol → ℝ) :
    P.variance f = (1 / 2 : ℝ) * ∑ x : Pol, ∑ y : Pol, P.p x * P.p y * (f x - f y) ^ 2 := by
  have hsq := P.expect_sq_eq_mean_sq_add_variance f
  unfold FinProb.expect at hsq
  have hexp : ∑ x : Pol, ∑ y : Pol, P.p x * P.p y * (f x - f y) ^ 2 =
      2 * (∑ x : Pol, P.p x * (f x) ^ 2) - 2 * (∑ x : Pol, P.p x * f x) ^ 2 := by
    have h1 : ∀ x y, P.p x * P.p y * (f x - f y) ^ 2 =
        P.p y * (P.p x * (f x) ^ 2) - 2 * (P.p x * f x) * (P.p y * f y) +
        P.p x * (P.p y * (f y) ^ 2) := fun x y => by ring
    have hinner : ∀ x, ∑ y : Pol, P.p x * P.p y * (f x - f y) ^ 2 =
        P.p x * (f x) ^ 2 - 2 * (P.p x * f x) * (∑ y : Pol, P.p y * f y) +
        P.p x * ∑ y : Pol, P.p y * (f y) ^ 2 := by
      intro x
      simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, P.sum_eq_one, one_mul]
    simp_rw [hinner, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, P.sum_eq_one, one_mul]
    ring
  rw [hexp]; linarith

/-- Pointwise Gibbs density lower bound: if `|f π| ≤ 1` and `0 ≤ lam`, then
`(gibbsPolicy Q f lam).p π ≥ exp(-2 * lam) * Q.p π`. -/
theorem gibbsPolicy_ge_exp_neg_two_mul (Q : FinProb Pol) (f : Pol → ℝ)
    (hf_ge : ∀ π, -1 ≤ f π) (hf_le : ∀ π, f π ≤ 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (π : Pol) :
    Real.exp (-2 * lam) * Q.p π ≤ (gibbsPolicy Q f lam).p π := by
  have hZ_pos : 0 < gibbsZ Q f lam := gibbsZ_pos Q f lam
  have hZ_le : gibbsZ Q f lam ≤ Real.exp lam := by
    unfold gibbsZ
    calc ∑ π', Q.p π' * Real.exp (lam * f π')
        ≤ ∑ π', Q.p π' * Real.exp lam :=
          sum_le_sum fun π' _ => mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [hf_le π'])) (Q.nonneg π')
      _ = Real.exp lam := by rw [← sum_mul, Q.sum_eq_one, one_mul]
  have hnum_ge : Q.p π * Real.exp (-lam) ≤ Q.p π * Real.exp (lam * f π) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hf_ge π])) (Q.nonneg π)
  have h1 : Q.p π * Real.exp (-lam) / Real.exp lam ≤ (gibbsPolicy Q f lam).p π := by
    unfold gibbsPolicy; dsimp only
    calc Q.p π * Real.exp (-lam) / Real.exp lam
        ≤ Q.p π * Real.exp (-lam) / gibbsZ Q f lam :=
          div_le_div_of_nonneg_left (mul_nonneg (Q.nonneg π) (Real.exp_pos _).le) hZ_pos hZ_le
      _ ≤ Q.p π * Real.exp (lam * f π) / gibbsZ Q f lam :=
          div_le_div_of_nonneg_right hnum_ge hZ_pos.le
  have hexp_eq : Real.exp (-2 * lam) * Q.p π = Q.p π * Real.exp (-lam) / Real.exp lam := by
    rw [mul_div_assoc, ← Real.exp_sub]; ring_nf
  linarith

/-- Global quantitative self-tilting lower bound: for `|f π| ≤ 1` and every `λ ≥ 0`,
`E_{P_λ}[f] - E_Q[f] ≥ ((1 - exp(-4λ)) / 4) * Var_Q(f)`. -/
theorem gibbs_expect_self_gain_ge (Q : FinProb Pol) (f : Pol → ℝ)
    (hf_ge : ∀ π, -1 ≤ f π) (hf_le : ∀ π, f π ≤ 1)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ((1 - Real.exp (-4 * lam)) / 4) * Q.variance f ≤
      (gibbsPolicy Q f lam).expect f - Q.expect f := by
  let g : ℝ → ℝ := fun t => (gibbsPolicy Q f t).expect f - ((1 - Real.exp (-4 * t)) / 4) * Q.variance f
  have hderiv_g : ∀ t ∈ Set.Icc (0 : ℝ) lam,
      HasDerivAt g ((gibbsPolicy Q f t).variance f - Real.exp (-4 * t) * Q.variance f) t := by
    intro t _
    have h1 := hasDerivAt_gibbs_expect_self Q f t
    have h2 : HasDerivAt (fun s => ((1 - Real.exp (-4 * s)) / 4) * Q.variance f)
        (Real.exp (-4 * t) * Q.variance f) t := by
      have ha : HasDerivAt (fun s : ℝ => -4 * s) (-4) t := by
        simpa using (hasDerivAt_id t).const_mul (-4 : ℝ)
      have hb : HasDerivAt (fun s => Real.exp (-4 * s)) (Real.exp (-4 * t) * (-4)) t := ha.exp
      have hc : HasDerivAt (fun s => (1 - Real.exp (-4 * s)) / 4)
          ((0 - Real.exp (-4 * t) * (-4)) / 4) t := ((hasDerivAt_const t (1 : ℝ)).sub hb).div_const 4
      have hd := hc.mul_const (Q.variance f)
      convert hd using 1; ring
    exact h1.sub h2
  have hderiv_nn : ∀ t ∈ Set.Icc (0 : ℝ) lam,
      0 ≤ (gibbsPolicy Q f t).variance f - Real.exp (-4 * t) * Q.variance f := by
    intro t ht
    rw [variance_eq_half_sum_sq_diff (gibbsPolicy Q f t) f, variance_eq_half_sum_sq_diff Q f]
    have hpair : Real.exp (-4 * t) * ∑ x : Pol, ∑ y : Pol, Q.p x * Q.p y * (f x - f y) ^ 2 ≤
        ∑ x : Pol, ∑ y : Pol, (gibbsPolicy Q f t).p x * (gibbsPolicy Q f t).p y * (f x - f y) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      have hx := gibbsPolicy_ge_exp_neg_two_mul Q f hf_ge hf_le ht.1 x
      have hy := gibbsPolicy_ge_exp_neg_two_mul Q f hf_ge hf_le ht.1 y
      have hprod : Real.exp (-4 * t) * (Q.p x * Q.p y) ≤
          (gibbsPolicy Q f t).p x * (gibbsPolicy Q f t).p y := by
        have h1 := mul_le_mul hx hy
          (mul_nonneg (Real.exp_pos _).le (Q.nonneg y)) ((gibbsPolicy Q f t).nonneg x)
        have hexp : Real.exp (-2 * t) * Real.exp (-2 * t) = Real.exp (-4 * t) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith [show Real.exp (-2 * t) * Q.p x * (Real.exp (-2 * t) * Q.p y) =
          Real.exp (-4 * t) * (Q.p x * Q.p y) by rw [← hexp]; ring]
      have hmul := mul_le_mul_of_nonneg_right hprod (sq_nonneg (f x - f y))
      linarith
    linarith
  have hmono : MonotoneOn g (Set.Icc 0 lam) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 lam)
      (fun t ht => (hderiv_g t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv_g t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv_g t (interior_subset ht)).deriv]
        exact hderiv_nn t (interior_subset ht))
  have hge := hmono ⟨le_rfl, hlam⟩ ⟨hlam, le_rfl⟩ hlam
  have hg0 : g 0 = Q.expect f := by
    dsimp only [g]; rw [gibbsPolicy_zero]; simp
  rw [hg0] at hge
  dsimp only [g] at hge
  linarith

/-- **Extension 2 (Global Quantitative Goldilocks' Law).**
For every `ε ∈ [0, 1]` and every `λ ≥ 0`, the discrete binary-erasure proxy `r̂_ε` achieves
`V̂_{P₀, λ} - V₀ ≥ ε * ((1 - exp(-4λ)) / 4) * E[Var_{P₀}(f*)]`
while communicating at most `ε · H(r*)` nats of mutual information. -/
theorem extension2_quantitative_goldilocks {Ω O Pol V : Type*}
    [Fintype Ω] [Fintype O] [DecidableEq O]
    [Fintype Pol] [DecidableEq Pol]
    [Fintype V] [DecidableEq V]
    (P : FinProb Ω) (ρ : Ω → Pol → FinProb O)
    (rStar : Ω → O → V) (val : V → ℝ) (P₀ : FinProb Pol)
    (hval_ge : ∀ v, -1 ≤ val v) (hval_le : ∀ v, val v ≤ 1)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    ε * ((1 - Real.exp (-4 * lam)) / 4) *
        P.expect (fun ω => P₀.variance (policyReward ρ (fun ω' o => val (rStar ω' o)) ω)) ≤
      regValue (FinProb.prod P (bernBool ε hε0 hε1))
        (fun ωb => ρ ωb.1) (fun ωb o => val (rStar ωb.1 o)) (erasureProxyVal rStar val) P₀ lam -
      regValue (FinProb.prod P (bernBool ε hε0 hε1))
        (fun ωb => ρ ωb.1) (fun ωb o => val (rStar ωb.1 o)) (erasureProxyVal rStar val) P₀ 0 := by
  set Pε := FinProb.prod P (bernBool ε hε0 hε1)
  have hdiff : regValue Pε (fun ωb => ρ ωb.1) (fun ωb o => val (rStar ωb.1 o)) (erasureProxyVal rStar val) P₀ lam -
      regValue Pε (fun ωb => ρ ωb.1) (fun ωb o => val (rStar ωb.1 o)) (erasureProxyVal rStar val) P₀ 0 =
      ε * P.expect (fun ω =>
        (gibbsPolicy P₀ (policyReward ρ (fun ω' o => val (rStar ω' o)) ω) lam).expect
          (policyReward ρ (fun ω' o => val (rStar ω' o)) ω) -
        P₀.expect (policyReward ρ (fun ω' o => val (rStar ω' o)) ω)) := by
    unfold regValue Pε FinProb.expect FinProb.prod bernBool
    simp_rw [gibbsPolicy_zero]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    have hfalse : policyReward (fun ωb => ρ ωb.1) (erasureProxyVal rStar val) (ω, false) = fun _ => 0 := by
      funext π; unfold policyReward erasureProxyVal; simp
    have htrue : policyReward (fun ωb => ρ ωb.1) (erasureProxyVal rStar val) (ω, true) =
        policyReward ρ (fun ω' o => val (rStar ω' o)) ω := by
      funext π; unfold policyReward erasureProxyVal; simp
    have hgibbs0 : gibbsPolicy P₀ (fun _ => 0) lam = P₀ := by
      ext π; simp [gibbsPolicy, gibbsZ, P₀.sum_eq_one]
    rw [hfalse, htrue, hgibbs0]
    have hrew : ∀ b : Bool, policyReward (fun ωb => ρ ωb.1) (fun ωb o => val (rStar ωb.1 o)) (ω, b) =
        policyReward ρ (fun ω' o => val (rStar ω' o)) ω := fun _ => rfl
    simp_rw [hrew]
    ring
  rw [hdiff, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hε0
  rw [← P.expect_smul]
  refine P.expect_mono fun ω => ?_
  have hf_ge : ∀ π, -1 ≤ policyReward ρ (fun ω' o => val (rStar ω' o)) ω π := by
    intro π; unfold policyReward
    calc (-1 : ℝ) = ∑ o, (ρ ω π).p o * (-1) := by rw [← sum_mul, (ρ ω π).sum_eq_one]; ring
      _ ≤ ∑ o, (ρ ω π).p o * val (rStar ω o) :=
          sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hval_ge _) ((ρ ω π).nonneg o)
  have hf_le : ∀ π, policyReward ρ (fun ω' o => val (rStar ω' o)) ω π ≤ 1 := by
    intro π; unfold policyReward
    calc ∑ o, (ρ ω π).p o * val (rStar ω o)
        ≤ ∑ o, (ρ ω π).p o * 1 :=
          sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hval_le _) ((ρ ω π).nonneg o)
      _ = 1 := by simp [(ρ ω π).sum_eq_one]
  exact gibbs_expect_self_gain_ge P₀ (policyReward ρ (fun ω' o => val (rStar ω' o)) ω) hf_ge hf_le hlam

/-- Explicit closed-form corollary at `λ = 1` under any information budget `K > 0`:
`V̂_{P₀, 1} - V₀ ≥ (ε / 8) * E[Var_{P₀}(f*)] > 0` with `I(r*; r̂_ε) ≤ K`. -/
theorem extension2_quantitative_goldilocks_at_one {Ω O Pol V : Type*}
    [Fintype Ω] [Fintype O] [DecidableEq O]
    [Fintype Pol] [DecidableEq Pol]
    [Fintype V] [DecidableEq V]
    (P : FinProb Ω) (ρ : Ω → Pol → FinProb O)
    (rStar : Ω → O → V) (val : V → ℝ) (P₀ : FinProb Pol)
    (hval_ge : ∀ v, -1 ≤ val v) (hval_le : ∀ v, val v ≤ 1)
    (K : ℝ) (hK : 0 < K) :
    let ε := min 1 (K / (shannonEntropy (P.map rStar) + 1))
    ∃ (hε0 : 0 < ε) (hε1 : ε ≤ 1),
      mutualInfo (FinProb.prod P (bernBool ε hε0.le hε1)) (rStar ∘ Prod.fst) (erasureProxy rStar) ≤ K ∧
      (ε / 8) * P.expect (fun ω => P₀.variance (policyReward ρ (fun ω' o => val (rStar ω' o)) ω)) ≤
        regValue (FinProb.prod P (bernBool ε hε0.le hε1))
          (fun ωb => ρ ωb.1) (fun ωb o => val (rStar ωb.1 o)) (erasureProxyVal rStar val) P₀ 1 -
        regValue (FinProb.prod P (bernBool ε hε0.le hε1))
          (fun ωb => ρ ωb.1) (fun ωb o => val (rStar ωb.1 o)) (erasureProxyVal rStar val) P₀ 0 := by
  intro ε
  have hH_nn : 0 ≤ shannonEntropy (P.map rStar) := shannonEntropy_nonneg (P.map rStar)
  have hε0 : 0 < ε := lt_min one_pos (div_pos hK (by linarith))
  have hε1 : ε ≤ 1 := min_le_left _ _
  refine ⟨hε0, hε1, ?_, ?_⟩
  · have h1 := mutualInfo_erasureProxy_le P rStar ε hε0.le hε1
    have h2 : ε ≤ K / (shannonEntropy (P.map rStar) + 1) := min_le_right _ _
    have h3 : ε * shannonEntropy (P.map rStar) ≤
        K / (shannonEntropy (P.map rStar) + 1) * shannonEntropy (P.map rStar) :=
      mul_le_mul_of_nonneg_right h2 hH_nn
    have h4 : K / (shannonEntropy (P.map rStar) + 1) * shannonEntropy (P.map rStar) ≤ K := by
      have hpos : 0 < shannonEntropy (P.map rStar) + 1 := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]; nlinarith
    linarith
  · have hq := extension2_quantitative_goldilocks P ρ rStar val P₀ hval_ge hval_le ε hε0.le hε1 1 zero_le_one
    have hexp_le : Real.exp (-4 * 1) ≤ 1 / 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 4 := by
        have := Real.add_one_le_exp (4 : ℝ); linarith
      have h2 : Real.exp (-4 * 1) = (Real.exp 4)⁻¹ := by rw [mul_one, Real.exp_neg]
      rw [h2, one_div]
      exact inv_anti₀ (by norm_num) h1
    have hcoeff : ε / 8 ≤ ε * ((1 - Real.exp (-4 * 1)) / 4) := by nlinarith
    have hvar_nn : 0 ≤ P.expect (fun ω => P₀.variance (policyReward ρ (fun ω' o => val (rStar ω' o)) ω)) :=
      P.expect_nonneg fun ω => P₀.variance_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_right hcoeff hvar_nn) hq

end QuantitativeGoldilocks

end ConsequentialistCatastrophe
