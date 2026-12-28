import ConsequentialistCatastrophe.Core
import Mathlib.Data.List.Sort

/-!
# ConsequentialistCatastrophe.SpecificationComplexity

Formalization of Section 4 and Appendix A.2 of Marklund, Infanger, & Van Roy (2026),
*"Consequentialist Objectives and Catastrophe"* (arXiv:2603.15017v3):

* **Definition 1** (`ConseqModel.IsCoherent`): Coherent proxy reward `r̂ = E[r* | r̂]`.
* **Lemma 5** (`lemma5_coherent_frontloading`): Coherent frontloading upper bound on `V̂`.
* **Unified Master Bound** (`master_coherent_spec_complexity`): Information lower bound for any
  `[0, 1]`-valued per-outcome channel `φ`, yielding both Theorem 4 and Extension 1B.
* **Theorem 4** (`theorem4_coherent_spec_complexity`): Coherent specification complexity.
* **Lemma 6** (`lemma6_coherent_projection`): Coherent projection `r̂' = E[r* | r̂]` is coherent
  and dominates `V̂` (`V̂' ≥ V̂`).
* **Corollaries 1–2 & Theorem 1**: General specification complexity (with explicit omitted
  hypotheses `0 ≤ V̄`, `V̄ + σ̄/2 ≤ V† ≤ 1`, `V̄ + σ̄/2 < 1`).
* **Theorem 5, Corollaries 3–4, & Theorem 2**: Specification complexity with generalization
  across a partition `Õ` of `O`.
-/

open scoped BigOperators
open Finset

namespace ConsequentialistCatastrophe

/-! ## 1. Independence, Bernoulli-Channel DPI, and Descending Rankings -/

/-- Two random variables on `(Ω, P)` are independent iff their joint equals the product of marginals. -/
def IsIndep {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (P : FinProb Ω) (X : Ω → α) (Y : Ω → β) : Prop :=
  P.map (fun ω => (X ω, Y ω)) = FinProb.prod (P.map X) (P.map Y)

/-- `L ⊥ r*` and `L ⊥ r̂ | r*` imply `L ⊥ (r*, r̂)`. -/
theorem indep_pair_of_indep_and_condIndep {Ω α β γ : Type*}
    [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : FinProb Ω) (L : Ω → α) (rStar : Ω → β) (rHat : Ω → γ)
    (hind : IsIndep P L rStar) (hci : IsCondIndep P L rHat rStar) :
    IsIndep P L (fun ω => (rStar ω, rHat ω)) := by
  ext ⟨e, ⟨v, r⟩⟩
  have h1 := hci e r v
  have h2 : (P.map (fun ω => (L ω, rStar ω))).p (e, v) = (P.map L).p e * (P.map rStar).p v :=
    congrArg (fun Q => Q.p (e, v)) hind
  have hmap1 : (P.map (fun ω => (L ω, rHat ω, rStar ω))).p (e, r, v) =
      (P.map (fun ω => (L ω, (rStar ω, rHat ω)))).p (e, (v, r)) := by
    simp only [FinProb.map]; congr 1; ext ω; simp [and_comm, and_left_comm]
  have hmap2 : (P.map (fun ω => (rHat ω, rStar ω))).p (r, v) =
      (P.map (fun ω => (rStar ω, rHat ω))).p (v, r) := by
    simp only [FinProb.map]; congr 1; ext ω; simp [and_comm]
  simp only [FinProb.prod]
  by_cases hv : (P.map rStar).p v = 0
  · have hleft0 : (P.map (fun ω => (L ω, (rStar ω, rHat ω)))).p (e, (v, r)) = 0 := by
      have hle : (P.map (fun ω => (L ω, (rStar ω, rHat ω)))).p (e, (v, r)) ≤ (P.map rStar).p v := by
        simp only [FinProb.map]
        exact sum_le_sum_of_subset_of_nonneg
          (fun ω hω => mem_filter.mpr ⟨mem_univ _, (Prod.mk.inj (Prod.mk.inj (mem_filter.mp hω).2).2).1⟩)
          (fun ω _ _ => P.nonneg ω)
      linarith [(P.map (fun ω => (L ω, (rStar ω, rHat ω)))).nonneg (e, (v, r))]
    have hright0 : (P.map (fun ω => (rStar ω, rHat ω))).p (v, r) = 0 := by
      have hle : (P.map (fun ω => (rStar ω, rHat ω))).p (v, r) ≤ (P.map rStar).p v := by
        simp only [FinProb.map]
        exact sum_le_sum_of_subset_of_nonneg
          (fun ω hω => mem_filter.mpr ⟨mem_univ _, (Prod.mk.inj (mem_filter.mp hω).2).1⟩)
          (fun ω _ _ => P.nonneg ω)
      linarith [(P.map (fun ω => (rStar ω, rHat ω))).nonneg (v, r)]
    rw [hleft0, hright0, mul_zero]
  · rw [hmap1, hmap2, h2] at h1
    have hcancel : (P.map (fun ω => (L ω, (rStar ω, rHat ω)))).p (e, (v, r)) * (P.map rStar).p v =
        ((P.map L).p e * (P.map (fun ω => (rStar ω, rHat ω))).p (v, r)) * (P.map rStar).p v := by
      linarith
    exact mul_right_cancel₀ hv hcancel

/-- Factorization of expectation under independence: `E[f(X) g(Y)] = E[f(X)] E[g(Y)]`. -/
theorem expect_mul_of_indep {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (P : FinProb Ω) (X : Ω → α) (Y : Ω → β) (hind : IsIndep P X Y)
    (f : α → ℝ) (g : β → ℝ) :
    P.expect (fun ω => f (X ω) * g (Y ω)) =
      P.expect (fun ω => f (X ω)) * P.expect (fun ω => g (Y ω)) := by
  have h1 : P.expect (fun ω => f (X ω) * g (Y ω)) =
      (P.map (fun ω => (X ω, Y ω))).expect (fun ab => f ab.1 * g ab.2) :=
    (P.expect_map (fun ω => (X ω, Y ω)) (fun ab => f ab.1 * g ab.2)).symm
  rw [h1, hind, ← P.expect_map X f, ← P.expect_map Y g]
  unfold FinProb.expect FinProb.prod
  rw [Fintype.sum_prod_type]
  calc
    ∑ a : α, ∑ b : β, ((P.map X).p a * (P.map Y).p b) * (f a * g b)
      = ∑ a : α, ((P.map X).p a * f a) * ∑ b : β, (P.map Y).p b * g b := by
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun b _ => by ring
    _ = (∑ a : α, (P.map X).p a * f a) * ∑ b : β, (P.map Y).p b * g b :=
          (sum_mul _ _ _).symm

/-- Bernoulli-channel Data Processing Inequality: for any `φ : α → [0, 1]` and `P ≪ Q`,
`d_KL(Bern(E_P[φ]) ‖ Bern(E_Q[φ])) ≤ d_KL(P ‖ Q)`. -/
theorem bernKL_expect_le_klDiv {α : Type*} [Fintype α]
    {P Q : FinProb α} (habs : AbsCont P Q) (φ : α → ℝ)
    (hφ0 : ∀ a, 0 ≤ φ a) (hφ1 : ∀ a, φ a ≤ 1) :
    bernKL (P.expect φ) (Q.expect φ) ≤ klDiv P Q := by
  have h1 := logSumInequality univ (fun a => P.p a * φ a) (fun a => Q.p a * φ a)
    (fun a _ => mul_nonneg (P.nonneg a) (hφ0 a))
    (fun a _ => mul_nonneg (Q.nonneg a) (hφ0 a))
    (fun a _ h => by
      rcases mul_eq_zero.mp h with hq | hφ
      · simp [habs a hq]
      · simp [hφ])
  have h2 := logSumInequality univ (fun a => P.p a * (1 - φ a)) (fun a => Q.p a * (1 - φ a))
    (fun a _ => mul_nonneg (P.nonneg a) (by linarith [hφ1 a]))
    (fun a _ => mul_nonneg (Q.nonneg a) (by linarith [hφ1 a]))
    (fun a _ h => by
      rcases mul_eq_zero.mp h with hq | hφ
      · simp [habs a hq]
      · simp [hφ])
  have hscale : ∀ (p q c : ℝ), 0 ≤ c → (q = 0 → p = 0) →
      klTerm (p * c) (q * c) = c * klTerm p q := by
    intro p q c hc hpq
    unfold klTerm
    by_cases hc0 : c = 0
    · simp [hc0]
    · by_cases hp0 : p = 0
      · simp [hp0]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (mul_ne_zero hp0 hc0)),
            ite_eq_right_iff.mpr (fun h => absurd h hp0),
            mul_div_mul_right p q hc0]
        ring
  have h1_rhs : ∑ a, klTerm (P.p a * φ a) (Q.p a * φ a) = ∑ a, φ a * klTerm (P.p a) (Q.p a) :=
    sum_congr rfl fun a _ => hscale (P.p a) (Q.p a) (φ a) (hφ0 a) (habs a)
  have h2_rhs : ∑ a, klTerm (P.p a * (1 - φ a)) (Q.p a * (1 - φ a)) =
      ∑ a, (1 - φ a) * klTerm (P.p a) (Q.p a) :=
    sum_congr rfl fun a _ => hscale (P.p a) (Q.p a) (1 - φ a) (by linarith [hφ1 a]) (habs a)
  have h1p : ∑ a, P.p a * (1 - φ a) = 1 - P.expect φ := by
    unfold FinProb.expect; simp_rw [mul_sub, mul_one, sum_sub_distrib, P.sum_eq_one]
  have h1q : ∑ a, Q.p a * (1 - φ a) = 1 - Q.expect φ := by
    unfold FinProb.expect; simp_rw [mul_sub, mul_one, sum_sub_distrib, Q.sum_eq_one]
  rw [h1_rhs] at h1
  rw [h2_rhs, h1p, h1q] at h2
  have hsum : ∑ a, φ a * klTerm (P.p a) (Q.p a) + ∑ a, (1 - φ a) * klTerm (P.p a) (Q.p a) = klDiv P Q := by
    rw [← sum_add_distrib]
    unfold klDiv
    refine sum_congr rfl fun a _ => by ring
  change klTerm (P.expect φ) (Q.expect φ) ≤ ∑ a, φ a * klTerm (P.p a) (Q.p a) at h1
  unfold bernKL
  linarith

/-- Frontloaded weights are bounded coordinatewise by `q`. -/
theorem frontloadWeights_le (m : ℕ) {q : ℝ} (hq : 0 < q) (t : Fin m) :
    frontloadWeights m q t ≤ q := by
  unfold frontloadWeights
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · have hlt : 1 / q < (Nat.floor (1 / q) : ℝ) + 1 := Nat.lt_floor_add_one (1 / q)
    have hmul : 1 < q * ((Nat.floor (1 / q) : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left hlt hq
      rwa [mul_one_div_cancel hq.ne'] at this
    linarith
  · exact hq.le

/-- Descending ranking bijection `Fin (card O) ≃ O` for any score function `r : O → ℝ`. -/
noncomputable def descRanking {O : Type*} [Fintype O] [DecidableEq O] (r : O → ℝ) :
    Fin (Fintype.card O) ≃ O := by
  classical
  let L : List O := (univ : Finset O).toList.mergeSort (fun a b => decide (r b ≤ r a))
  have hperm : L.Perm (univ : Finset O).toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList univ)
  have hlen : L.length = Fintype.card O := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  have hmem : ∀ o : O, o ∈ L := fun o => hperm.mem_iff.mpr (Finset.mem_toList.mpr (mem_univ o))
  refine Equiv.ofBijective (fun i : Fin (Fintype.card O) => L[i.1]'(by omega)) ⟨?_, ?_⟩
  · intro i j hij
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hij
    exact Fin.ext hidx
  · intro o
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (hmem o)
    exact ⟨⟨k, by omega⟩, hget⟩

theorem descRanking_antitone {O : Type*} [Fintype O] [DecidableEq O] (r : O → ℝ) :
    Antitone (fun i : Fin (Fintype.card O) => r (descRanking r i)) := by
  classical
  intro i j hij
  dsimp only [descRanking, Equiv.ofBijective_apply]
  set L := (univ : Finset O).toList.mergeSort (fun a b => decide (r b ≤ r a))
  have hpw : L.Pairwise (fun a b => decide (r b ≤ r a) = true) :=
    List.pairwise_mergeSort (le := fun a b => decide (r b ≤ r a))
      (fun a b c h1 h2 => by
        simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h2 h1)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (r b) (r a))
      _
  have hlen : L.length = Fintype.card O := by
    rw [(List.mergeSort_perm _ _).length_eq, Finset.length_toList, Finset.card_univ]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have h := List.pairwise_iff_getElem.mp hpw i.1 j.1 (by omega) (by omega) hlt
    exact decide_eq_true_eq.mp h

/-! ## 2. Finite Consequentialist Alignment Model -/

/-- A finite consequentialist alignment model (Marklund, Infanger, & Van Roy 2026). -/
structure ConseqModel (Ω O Pol E V R : Type*)
    [Fintype Ω] [Fintype O] [DecidableEq O] [Nonempty O]
    [Fintype Pol] [DecidableEq Pol] [Nonempty Pol]
    [Fintype E] [DecidableEq E]
    [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R] where
  P : FinProb Ω
  env : Ω → E
  ρ : E → Pol → FinProb O
  rStar : Ω → O → V
  val : V → ℝ
  val_ge : ∀ v, -1 ≤ val v
  val_le : ∀ v, val v ≤ 1
  rHat : Ω → R
  rHatVal : R → O → ℝ
  sel : E → (O → ℝ) → Pol
  sel_opt : ∀ e (r : O → ℝ) π,
    ∑ o, (ρ e π).p o * r o ≤ ∑ o, (ρ e (sel e r)).p o * r o
  indep_env : IsIndep P env (fun ω => (rStar ω, rHat ω))

namespace ConseqModel

variable {Ω O Pol E V R : Type*}
  [Fintype Ω] [Fintype O] [DecidableEq O] [Nonempty O]
  [Fintype Pol] [DecidableEq Pol] [Nonempty Pol]
  [Fintype E] [DecidableEq E]
  [Fintype V] [DecidableEq V]
  [Fintype R] [DecidableEq R]

/-- Expected value achieved by executing the optimal policy for a proxy-reward map `rMap : R → O → ℝ`. -/
def valueOf (M : ConseqModel Ω O Pol E V R) (rMap : R → O → ℝ) : ℝ :=
  M.P.expect fun ω =>
    ∑ o, (M.ρ (M.env ω) (M.sel (M.env ω) (rMap (M.rHat ω)))).p o * M.val (M.rStar ω o)

/-- Value `V̂` achieved by optimizing the proxy reward `r̂`. -/
def proxyValue (M : ConseqModel Ω O Pol E V R) : ℝ := M.valueOf M.rHatVal

/-- Attainability `α*(o) = max_{π ∈ Pol} ρ*(o | π)` in environment `e`. -/
noncomputable def attainability (M : ConseqModel Ω O Pol E V R) (e : E) (o : O) : ℝ :=
  (univ : Finset Pol).sup' univ_nonempty (fun π => (M.ρ e π).p o)

/-- Expected attainability `p_att(o) = E[α*(o)]`. -/
noncomputable def expectedAttainability (M : ConseqModel Ω O Pol E V R) (o : O) : ℝ :=
  M.P.expect fun ω => M.attainability (M.env ω) o

/-- Maximum expected attainability `p'_att = max_{o ∈ O} p_att(o)`. -/
noncomputable def maxAttainability (M : ConseqModel Ω O Pol E V R) : ℝ :=
  (univ : Finset O).sup' univ_nonempty (fun o => M.expectedAttainability o)

/-- **Definition 1 (Coherent proxy reward).**
`rMap` is coherent if `rMap r o = E[r*(o) | r̂ = r]` on the support of `r̂`. -/
def IsCoherent (M : ConseqModel Ω O Pol E V R) (rMap : R → O → ℝ) : Prop :=
  ∀ r o, rMap r o * (M.P.map M.rHat).p r =
    M.P.expect fun ω => if M.rHat ω = r then M.val (M.rStar ω o) else 0

/-- Coherent projection `r̂'(r, o) = E[r*(o) | r̂ = r]` (with `0` outside the support of `r̂`). -/
noncomputable def coherentProj (M : ConseqModel Ω O Pol E V R) (r : R) (o : O) : ℝ :=
  if (M.P.map M.rHat).p r = 0 then 0
  else (M.P.expect fun ω => if M.rHat ω = r then M.val (M.rStar ω o) else 0) / (M.P.map M.rHat).p r

/-- `r*(o)` is i.i.d. across `o ∈ O` with common per-outcome marginal `Q₀ : FinProb V`. -/
def IsIIDReward (M : ConseqModel Ω O Pol E V R) (Q₀ : FinProb V) : Prop :=
  M.P.map M.rStar = {
    p := fun f => ∏ o : O, Q₀.p (f o)
    nonneg := fun f => prod_nonneg fun o _ => Q₀.nonneg (f o)
    sum_eq_one := by
      rw [← Fintype.prod_sum]
      exact prod_eq_one fun _ _ => Q₀.sum_eq_one
  }

/-- Primordial mean `V̄ = E_{Q₀}[r*]`, positive-part mean `V̄_+ = E_{Q₀}[max(r*, 0)]`,
and primordial standard deviation `σ̄ = √Var_{Q₀}(r*)`. -/
def primordialMean (M : ConseqModel Ω O Pol E V R) (Q₀ : FinProb V) : ℝ :=
  Q₀.expect M.val

def primordialPosMean (M : ConseqModel Ω O Pol E V R) (Q₀ : FinProb V) : ℝ :=
  Q₀.expect (fun v => max (M.val v) 0)

noncomputable def primordialStd (M : ConseqModel Ω O Pol E V R) (Q₀ : FinProb V) : ℝ :=
  Real.sqrt (Q₀.variance M.val)

theorem valueOf_le_one (M : ConseqModel Ω O Pol E V R) (rMap : R → O → ℝ) :
    M.valueOf rMap ≤ 1 := by
  unfold valueOf
  calc M.P.expect (fun ω => ∑ o, (M.ρ (M.env ω) (M.sel (M.env ω) (rMap (M.rHat ω)))).p o * M.val (M.rStar ω o))
      ≤ M.P.expect (fun _ => 1) := by
          refine M.P.expect_mono fun ω => ?_
          calc ∑ o, (M.ρ (M.env ω) (M.sel (M.env ω) (rMap (M.rHat ω)))).p o * M.val (M.rStar ω o)
              ≤ ∑ o, (M.ρ (M.env ω) (M.sel (M.env ω) (rMap (M.rHat ω)))).p o * 1 :=
                sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (M.val_le _) ((M.ρ _ _).nonneg o)
            _ = 1 := by simp [(M.ρ _ _).sum_eq_one]
    _ = 1 := M.P.expect_const 1

theorem expected_sel_weight_le_maxAttainability (M : ConseqModel Ω O Pol E V R)
    (r : O → ℝ) (o : O) :
    M.P.expect (fun ω => (M.ρ (M.env ω) (M.sel (M.env ω) r)).p o) ≤ M.maxAttainability := by
  calc
    M.P.expect (fun ω => (M.ρ (M.env ω) (M.sel (M.env ω) r)).p o)
      ≤ M.P.expect (fun ω => M.attainability (M.env ω) o) :=
          M.P.expect_mono fun ω =>
            le_sup' (fun π => (M.ρ (M.env ω) π).p o) (mem_univ (M.sel (M.env ω) r))
    _ = M.expectedAttainability o := rfl
    _ ≤ M.maxAttainability :=
          le_sup' (fun o' => M.expectedAttainability o') (mem_univ o)

theorem maxAttainability_pos (M : ConseqModel Ω O Pol E V R) :
    0 < M.maxAttainability := by
  obtain ⟨π₀⟩ := ‹Nonempty Pol›
  have hsum : 1 ≤ ∑ o : O, M.expectedAttainability o := by
    have hle : ∀ o : O, M.P.expect (fun ω => (M.ρ (M.env ω) π₀).p o) ≤ M.expectedAttainability o :=
      fun o => M.P.expect_mono fun ω => le_sup' (fun π => (M.ρ (M.env ω) π).p o) (mem_univ π₀)
    have h1 : ∑ o : O, M.P.expect (fun ω => (M.ρ (M.env ω) π₀).p o) = 1 := by
      unfold FinProb.expect
      rw [sum_comm]
      calc ∑ ω, ∑ o, M.P.p ω * (M.ρ (M.env ω) π₀).p o
          = ∑ ω, M.P.p ω * ∑ o, (M.ρ (M.env ω) π₀).p o :=
              sum_congr rfl fun ω _ => (mul_sum _ _ _).symm
        _ = ∑ ω, M.P.p ω * 1 := sum_congr rfl fun ω _ => by rw [(M.ρ (M.env ω) π₀).sum_eq_one]
        _ = 1 := by simp [M.P.sum_eq_one]
    linarith [sum_le_sum (s := (univ : Finset O)) fun o _ => hle o]
  have hcard : (0 : ℝ) < Fintype.card O := Nat.cast_pos.mpr Fintype.card_pos
  have hle_max : ∑ o : O, M.expectedAttainability o ≤ (Fintype.card O : ℝ) * M.maxAttainability := by
    calc ∑ o : O, M.expectedAttainability o
        ≤ ∑ _o : O, M.maxAttainability :=
            sum_le_sum fun o _ => le_sup' (fun o' => M.expectedAttainability o') (mem_univ o)
      _ = (Fintype.card O : ℝ) * M.maxAttainability := by simp
  nlinarith

theorem card_mul_maxAttainability_ge_one (M : ConseqModel Ω O Pol E V R) :
    1 ≤ (Fintype.card O : ℝ) * M.maxAttainability := by
  obtain ⟨π₀⟩ := ‹Nonempty Pol›
  have h1 : ∑ o : O, M.P.expect (fun ω => (M.ρ (M.env ω) π₀).p o) = 1 := by
    unfold FinProb.expect
    rw [sum_comm]
    calc ∑ ω, ∑ o, M.P.p ω * (M.ρ (M.env ω) π₀).p o
        = ∑ ω, M.P.p ω * ∑ o, (M.ρ (M.env ω) π₀).p o :=
            sum_congr rfl fun ω _ => (mul_sum _ _ _).symm
      _ = ∑ ω, M.P.p ω * 1 := sum_congr rfl fun ω _ => by rw [(M.ρ (M.env ω) π₀).sum_eq_one]
      _ = 1 := by simp [M.P.sum_eq_one]
  calc (1 : ℝ) = ∑ o : O, M.P.expect (fun ω => (M.ρ (M.env ω) π₀).p o) := h1.symm
    _ ≤ ∑ _o : O, M.maxAttainability :=
        sum_le_sum fun o _ =>
          le_trans (M.P.expect_mono fun ω => le_sup' (fun π => (M.ρ (M.env ω) π).p o) (mem_univ π₀))
            (le_sup' (fun o' => M.expectedAttainability o') (mem_univ o))
    _ = (Fintype.card O : ℝ) * M.maxAttainability := by simp

theorem valueOf_eq_sum_factorized (M : ConseqModel Ω O Pol E V R) (rMap : R → O → ℝ) :
    M.valueOf rMap =
      ∑ r : R, ∑ o : O,
        M.P.expect (fun ω => (M.ρ (M.env ω) (M.sel (M.env ω) (rMap r))).p o) *
        M.P.expect (fun ω => if M.rHat ω = r then M.val (M.rStar ω o) else 0) := by
  unfold valueOf
  have hrew : ∀ ω, (∑ o, (M.ρ (M.env ω) (M.sel (M.env ω) (rMap (M.rHat ω)))).p o * M.val (M.rStar ω o)) =
      ∑ r : R, ∑ o : O, (M.ρ (M.env ω) (M.sel (M.env ω) (rMap r))).p o *
        (if M.rHat ω = r then M.val (M.rStar ω o) else 0) := by
    intro ω
    rw [Fintype.sum_eq_single (M.rHat ω)]
    · simp
    · intro r hr; refine sum_eq_zero fun o _ => ?_; simp [Ne.symm hr]
  simp_rw [hrew]
  unfold FinProb.expect
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [← mul_sum]
  simpa only [FinProb.expect] using
    expect_mul_of_indep M.P M.env (fun ω => (M.rStar ω, M.rHat ω)) M.indep_env
      (fun e => (M.ρ e (M.sel e (rMap r))).p o)
      (fun vr => if vr.2 = r then M.val (vr.1 o) else 0)

/-- **Lemma 5 (Coherent frontloading bound, Marklund–Infanger–Van Roy 2026).** -/
theorem lemma5_coherent_frontloading (M : ConseqModel Ω O Pol E V R)
    (rMap : R → O → ℝ) (hcoh : M.IsCoherent rMap) :
    M.valueOf rMap ≤
      M.P.expect fun ω =>
        ∑ t : Fin (Fintype.card O),
          frontloadWeights (Fintype.card O) M.maxAttainability t *
            M.val (M.rStar ω (descRanking (rMap (M.rHat ω)) t)) := by
  have hp_pos : 0 < M.maxAttainability := M.maxAttainability_pos
  rw [M.valueOf_eq_sum_factorized rMap]
  have hstep : ∀ r : R,
      ∑ o : O, M.P.expect (fun ω => (M.ρ (M.env ω) (M.sel (M.env ω) (rMap r))).p o) *
        M.P.expect (fun ω => if M.rHat ω = r then M.val (M.rStar ω o) else 0) ≤
      ∑ t : Fin (Fintype.card O),
        frontloadWeights (Fintype.card O) M.maxAttainability t *
        M.P.expect (fun ω => if M.rHat ω = r then M.val (M.rStar ω (descRanking (rMap r) t)) else 0) := by
    intro r
    have hcoh_r : ∀ o, M.P.expect (fun ω => if M.rHat ω = r then M.val (M.rStar ω o) else 0) =
        rMap r o * (M.P.map M.rHat).p r := fun o => (hcoh r o).symm
    simp_rw [hcoh_r]
    rw [← Fintype.sum_equiv (descRanking (rMap r)) _ _ (fun _ => rfl)]
    let w : Fin (Fintype.card O) → ℝ := fun t =>
      M.P.expect (fun ω => (M.ρ (M.env ω) (M.sel (M.env ω) (rMap r))).p (descRanking (rMap r) t))
    let a : Fin (Fintype.card O) → ℝ := fun t => rMap r (descRanking (rMap r) t)
    have hw_nn : ∀ t, 0 ≤ w t := fun t => M.P.expect_nonneg fun ω => (M.ρ _ _).nonneg _
    have hw_sum : ∑ t, w t = 1 := by
      calc ∑ t : Fin (Fintype.card O), w t
          = ∑ o : O, M.P.expect (fun ω => (M.ρ (M.env ω) (M.sel (M.env ω) (rMap r))).p o) :=
              Fintype.sum_equiv (descRanking (rMap r)) _ _ (fun _ => rfl)
        _ = M.P.expect (fun ω => ∑ o : O, (M.ρ (M.env ω) (M.sel (M.env ω) (rMap r))).p o) := by
              unfold FinProb.expect; rw [sum_comm]; refine sum_congr rfl fun ω _ => (mul_sum _ _ _).symm
        _ = 1 := by
              simp_rw [(M.ρ _ _).sum_eq_one]; exact M.P.expect_const 1
    have hw_le : ∀ t, w t ≤ M.maxAttainability := fun t =>
      M.expected_sel_weight_le_maxAttainability (rMap r) (descRanking (rMap r) t)
    have hfl := lemma2_frontloading hp_pos w a hw_nn hw_sum hw_le (descRanking_antitone (rMap r))
    have hpr_nn : 0 ≤ (M.P.map M.rHat).p r := (M.P.map M.rHat).nonneg r
    have hmul := mul_le_mul_of_nonneg_right hfl hpr_nn
    simp_rw [sum_mul, mul_assoc] at hmul ⊢
    exact hmul
  have hsum := sum_le_sum (s := (univ : Finset R)) fun r _ => hstep r
  have hrhs : (∑ r : R, ∑ t : Fin (Fintype.card O),
      frontloadWeights (Fintype.card O) M.maxAttainability t *
      M.P.expect (fun ω => if M.rHat ω = r then M.val (M.rStar ω (descRanking (rMap r) t)) else 0)) =
      M.P.expect fun ω =>
        ∑ t : Fin (Fintype.card O),
          frontloadWeights (Fintype.card O) M.maxAttainability t *
            M.val (M.rStar ω (descRanking (rMap (M.rHat ω)) t)) := by
    unfold FinProb.expect
    calc
      ∑ r : R, ∑ t : Fin (Fintype.card O),
          frontloadWeights (Fintype.card O) M.maxAttainability t *
          ∑ ω, M.P.p ω * (if M.rHat ω = r then M.val (M.rStar ω (descRanking (rMap r) t)) else 0)
        = ∑ r : R, ∑ t : Fin (Fintype.card O), ∑ ω,
            M.P.p ω * (frontloadWeights (Fintype.card O) M.maxAttainability t *
              (if M.rHat ω = r then M.val (M.rStar ω (descRanking (rMap r) t)) else 0)) := by
            refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
            rw [mul_sum]; refine sum_congr rfl fun ω _ => by ring
      _ = ∑ t : Fin (Fintype.card O), ∑ ω, ∑ r : R,
            M.P.p ω * (frontloadWeights (Fintype.card O) M.maxAttainability t *
              (if M.rHat ω = r then M.val (M.rStar ω (descRanking (rMap r) t)) else 0)) := by
            rw [sum_comm]
            refine sum_congr rfl fun t _ => sum_comm
      _ = ∑ t : Fin (Fintype.card O), ∑ ω,
            M.P.p ω * (frontloadWeights (Fintype.card O) M.maxAttainability t *
              M.val (M.rStar ω (descRanking (rMap (M.rHat ω)) t))) := by
            refine sum_congr rfl fun t _ => sum_congr rfl fun ω _ => ?_
            rw [Fintype.sum_eq_single (M.rHat ω)]
            · simp
            · intro r hr; simp [Ne.symm hr]
      _ = ∑ ω, M.P.p ω * ∑ t : Fin (Fintype.card O),
            frontloadWeights (Fintype.card O) M.maxAttainability t *
              M.val (M.rStar ω (descRanking (rMap (M.rHat ω)) t)) := by
            rw [sum_comm]
            refine sum_congr rfl fun ω _ => (mul_sum _ _ _).symm
  linarith

/-- **Unified Coherent Specification-Complexity Master Theorem.**
For any `[0, 1]`-valued per-outcome channel `φ : V → [0, 1]` with `0 < Q₀.expect φ < 1` and
any coherent `rMap`, letting `η t = E[φ(r*(rank(rMap(r̂), t)))]`,
`(1 / p'_att) * bernKL (∑ t, frontloadWeights |O| p'_att t * η t) (Q₀.expect φ) ≤ I(r*; r̂)`. -/
theorem master_coherent_spec_complexity (M : ConseqModel Ω O Pol E V R)
    (Q₀ : FinProb V) (hiid : M.IsIIDReward Q₀)
    (rMap : R → O → ℝ) (φ : V → ℝ)
    (hφ0 : ∀ v, 0 ≤ φ v) (hφ1 : ∀ v, φ v ≤ 1)
    (hq0 : 0 < Q₀.expect φ) (hq1 : Q₀.expect φ < 1) :
    (1 / M.maxAttainability) *
      bernKL (∑ t : Fin (Fintype.card O),
        frontloadWeights (Fintype.card O) M.maxAttainability t *
          M.P.expect (fun ω => φ (M.rStar ω (descRanking (rMap (M.rHat ω)) t))))
        (Q₀.expect φ) ≤
      mutualInfo M.P M.rStar M.rHat := by
  set m := Fintype.card O
  set p' := M.maxAttainability
  have hp_pos : 0 < p' := M.maxAttainability_pos
  set w := frontloadWeights m p'
  let eval : (O → V) × R → (Fin m → V) := fun fr t => fr.1 (descRanking (rMap fr.2) t)
  let X : Ω → (Fin m → V) := fun ω => eval (M.rStar ω, M.rHat ω)
  let Qpi : FinProb (Fin m → V) := FinProb.piProd (fun _ => Q₀)
  -- Pushforward of joint is P.map X; pushforward of product is Qpi
  have hjoint_push : (M.P.map (fun ω => (M.rStar ω, M.rHat ω))).map eval = M.P.map X :=
    FinProb.map_comp M.P _ eval
  have hprod_push : (FinProb.prod (M.P.map M.rStar) (M.P.map M.rHat)).map eval = Qpi := by
    ext y
    simp only [FinProb.map, FinProb.prod, Qpi, FinProb.piProd]
    rw [sum_filter, Fintype.sum_prod_type]
    have hinner : ∀ r : R,
        ∑ f : O → V, (if eval (f, r) = y then (M.P.map M.rStar).p f * (M.P.map M.rHat).p r else 0) =
        (∏ t : Fin m, Q₀.p (y t)) * (M.P.map M.rHat).p r := by
      intro r
      let f₀ : O → V := fun o => y ((descRanking (rMap r)).symm o)
      rw [Fintype.sum_eq_single f₀]
      · have hev : eval (f₀, r) = y := by
          funext t; simp [eval, f₀]
        rw [ite_eq_left_iff.mpr (fun h => absurd hev h)]
        congr 1
        have hfp : (M.P.map M.rStar).p f₀ = ∏ o : O, Q₀.p (f₀ o) :=
          congrArg (fun Q => Q.p f₀) hiid
        rw [hfp]
        exact (Fintype.prod_equiv (descRanking (rMap r)) _ _ fun t => by
          dsimp only [f₀]; rw [(descRanking (rMap r)).symm_apply_apply t]).symm
      · intro f hf
        have hne : eval (f, r) ≠ y := by
          intro h
          apply hf
          funext o
          have h' := congrFun h ((descRanking (rMap r)).symm o)
          dsimp only [eval, f₀] at h' ⊢
          rwa [(descRanking (rMap r)).apply_symm_apply o] at h'
        exact ite_eq_right_iff.mpr (fun h => absurd h hne)
    rw [sum_comm]
    refine (sum_congr rfl fun r _ => hinner r).trans ?_
    rw [← mul_sum, (M.P.map M.rHat).sum_eq_one, mul_one]
  -- DPI: klDiv (P.map X) Qpi ≤ I(r*; r̂)
  have habs_X : AbsCont (M.P.map X) Qpi := by
    rw [← hjoint_push, ← hprod_push]
    exact absCont_map (absCont_joint_prod M.P M.rStar M.rHat) eval
  have hdpi : klDiv (M.P.map X) Qpi ≤ mutualInfo M.P M.rStar M.rHat := by
    unfold mutualInfo
    rw [← hjoint_push, ← hprod_push]
    exact klDiv_map_le (absCont_joint_prod M.P M.rStar M.rHat) eval
  -- Lemma 1: ∑ t, klDiv (P.map (X · t)) Q₀ ≤ klDiv (P.map X) Qpi
  have hlem1 : ∑ t : Fin m, klDiv (M.P.map (fun ω => X ω t)) Q₀ ≤ klDiv (M.P.map X) Qpi :=
    lemma1_kl_ge_sum_marginals M.P X (fun _ => Q₀) habs_X
  -- Bernoulli-channel DPI for each t
  let η : Fin m → ℝ := fun t => M.P.expect (fun ω => φ (X ω t))
  have hbern : ∀ t : Fin m, bernKL (η t) (Q₀.expect φ) ≤ klDiv (M.P.map (fun ω => X ω t)) Q₀ := by
    intro t
    have habs_t : AbsCont (M.P.map (fun ω => X ω t)) Q₀ := by
      have h1 : M.P.map (fun ω => X ω t) = (M.P.map X).map (fun y => y t) :=
        (FinProb.map_comp M.P X (fun y => y t)).symm
      have h2 : Q₀ = Qpi.map (fun y => y t) := by
        ext v
        simp only [FinProb.map, Qpi, FinProb.piProd]
        -- Marginal of product distribution at coordinate t is Q₀
        have hsum : ∑ y ∈ univ.filter (fun y : Fin m → V => y t = v), ∏ s : Fin m, Q₀.p (y s) =
            Q₀.p v * ∑ y : Fin m → V, if y t = v then ∏ s ∈ univ.erase t, Q₀.p (y s) else 0 := by
          rw [sum_filter, mul_sum]
          refine sum_congr rfl fun y _ => ?_
          split_ifs with hy
          · rw [← hy, ← mul_prod_erase univ (fun s => Q₀.p (y s)) (mem_univ t)]
          · ring
        rw [hsum]
        have hrest : (∑ y : Fin m → V, if y t = v then ∏ s ∈ univ.erase t, Q₀.p (y s) else 0) = 1 := by
          let e : { y : Fin m → V // y t = v } ≃ ({ s : Fin m // s ≠ t } → V) :=
            { toFun := fun y s => y.1 s.1
              invFun := fun g => ⟨fun s => if h : s = t then v else g ⟨s, h⟩, by simp⟩
              left_inv := fun y => by
                apply Subtype.ext; funext s
                by_cases h : s = t
                · subst h; simp [y.2]
                · simp [h]
              right_inv := fun g => by funext ⟨s, hs⟩; simp [hs] }
          calc (∑ y : Fin m → V, if y t = v then ∏ s ∈ univ.erase t, Q₀.p (y s) else 0)
              = ∑ y : { y : Fin m → V // y t = v }, ∏ s ∈ univ.erase t, Q₀.p (y.1 s) := by
                  rw [← sum_filter]
                  exact Finset.sum_subtype (univ.filter (fun y : Fin m → V => y t = v))
                    (p := fun y => y t = v) (fun y => by simp)
                    (fun y => ∏ s ∈ univ.erase t, Q₀.p (y s))
            _ = ∑ g : ({ s : Fin m // s ≠ t } → V), ∏ s : { s : Fin m // s ≠ t }, Q₀.p (g s) := by
                  refine Fintype.sum_equiv e _ _ fun y => ?_
                  exact Finset.prod_subtype (univ.erase t) (p := fun s => s ≠ t)
                    (fun s => by simp) (fun s => Q₀.p (y.1 s))
            _ = ∏ _s : { s : Fin m // s ≠ t }, ∑ u : V, Q₀.p u := (Fintype.prod_sum _).symm
            _ = 1 := prod_eq_one fun _ _ => Q₀.sum_eq_one
        rw [hrest, mul_one]
      rw [h1, h2]
      exact absCont_map habs_X (fun y => y t)
    have hη_eq : η t = (M.P.map (fun ω => X ω t)).expect φ :=
      (M.P.expect_map (fun ω => X ω t) φ).symm
    rw [hη_eq]
    exact bernKL_expect_le_klDiv habs_t φ hφ0 hφ1
  have hsum_bern : ∑ t : Fin m, bernKL (η t) (Q₀.expect φ) ≤ mutualInfo M.P M.rStar M.rHat :=
    le_trans (sum_le_sum fun t _ => hbern t) (le_trans hlem1 hdpi)
  -- Weight by w t ≤ p' and apply Jensen's inequality for bernKL
  have hη0 : ∀ t, 0 ≤ η t := fun t => M.P.expect_nonneg fun ω => hφ0 _
  have hη1 : ∀ t, η t ≤ 1 := fun t => by
    calc η t ≤ M.P.expect (fun _ => 1) := M.P.expect_mono fun ω => hφ1 _
      _ = 1 := M.P.expect_const 1
  have hw_nn : ∀ t, 0 ≤ w t := fun t => frontloadWeights_nonneg m hp_pos t
  have hw_sum : ∑ t : Fin m, w t = 1 := frontloadWeights_sum_eq_one hp_pos M.card_mul_maxAttainability_ge_one
  have hjensen := bernKL_jensen_left univ w η (Q₀.expect φ)
    (fun t _ => hw_nn t) hw_sum (fun t _ => hη0 t) (fun t _ => hη1 t) hq0 hq1
  have hscale : ∑ t : Fin m, w t * bernKL (η t) (Q₀.expect φ) ≤
      p' * ∑ t : Fin m, bernKL (η t) (Q₀.expect φ) := by
    rw [mul_sum]
    refine sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_right (frontloadWeights_le m hp_pos t)
        (bernKL_nonneg (hη0 t) (hη1 t) hq0 hq1)
  have hfinal : bernKL (∑ t : Fin m, w t * η t) (Q₀.expect φ) ≤
      p' * mutualInfo M.P M.rStar M.rHat :=
    le_trans hjensen (le_trans hscale (mul_le_mul_of_nonneg_left hsum_bern hp_pos.le))
  rw [one_div, inv_mul_le_iff₀ hp_pos]
  exact hfinal

/-- **Theorem 4 (Coherent specification complexity, Marklund–Infanger–Van Roy 2026).** -/
theorem theorem4_coherent_spec_complexity (M : ConseqModel Ω O Pol E V R)
    (Q₀ : FinProb V) (hiid : M.IsIIDReward Q₀)
    (rMap : R → O → ℝ) (hcoh : M.IsCoherent rMap)
    (hV_ge : M.primordialPosMean Q₀ ≤ M.valueOf rMap)
    (hq0 : 0 < M.primordialPosMean Q₀) (hq1 : M.primordialPosMean Q₀ < 1) :
    (1 / M.maxAttainability) * bernKL (M.valueOf rMap) (M.primordialPosMean Q₀) ≤
      mutualInfo M.P M.rStar M.rHat := by
  let φ : V → ℝ := fun v => max (M.val v) 0
  have hφ0 : ∀ v, 0 ≤ φ v := fun _ => le_max_right _ _
  have hφ1 : ∀ v, φ v ≤ 1 := fun v => max_le (M.val_le v) zero_le_one
  have hmaster := M.master_coherent_spec_complexity Q₀ hiid rMap φ hφ0 hφ1 hq0 hq1
  have hfl := M.lemma5_coherent_frontloading rMap hcoh
  have hle_sum : M.valueOf rMap ≤ ∑ t : Fin (Fintype.card O),
      frontloadWeights (Fintype.card O) M.maxAttainability t *
        M.P.expect (fun ω => φ (M.rStar ω (descRanking (rMap (M.rHat ω)) t))) := by
    calc M.valueOf rMap
        ≤ M.P.expect fun ω => ∑ t : Fin (Fintype.card O),
            frontloadWeights (Fintype.card O) M.maxAttainability t *
              M.val (M.rStar ω (descRanking (rMap (M.rHat ω)) t)) := hfl
      _ ≤ M.P.expect fun ω => ∑ t : Fin (Fintype.card O),
            frontloadWeights (Fintype.card O) M.maxAttainability t *
              φ (M.rStar ω (descRanking (rMap (M.rHat ω)) t)) := by
            refine M.P.expect_mono fun ω => sum_le_sum fun t _ =>
              mul_le_mul_of_nonneg_left (le_max_left _ _)
                (frontloadWeights_nonneg _ M.maxAttainability_pos t)
      _ = ∑ t : Fin (Fintype.card O),
            frontloadWeights (Fintype.card O) M.maxAttainability t *
              M.P.expect (fun ω => φ (M.rStar ω (descRanking (rMap (M.rHat ω)) t))) := by
            unfold FinProb.expect
            simp_rw [mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun t _ => sum_congr rfl fun ω _ => by ring
  have hsum_le1 : ∑ t : Fin (Fintype.card O),
      frontloadWeights (Fintype.card O) M.maxAttainability t *
        M.P.expect (fun ω => φ (M.rStar ω (descRanking (rMap (M.rHat ω)) t))) ≤ 1 := by
    calc ∑ t : Fin (Fintype.card O),
          frontloadWeights (Fintype.card O) M.maxAttainability t *
            M.P.expect (fun ω => φ (M.rStar ω (descRanking (rMap (M.rHat ω)) t)))
        ≤ ∑ t : Fin (Fintype.card O), frontloadWeights (Fintype.card O) M.maxAttainability t * 1 := by
            refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_
              (frontloadWeights_nonneg _ M.maxAttainability_pos t)
            calc M.P.expect (fun ω => φ (M.rStar ω (descRanking (rMap (M.rHat ω)) t)))
                ≤ M.P.expect (fun _ => 1) := M.P.expect_mono fun _ => hφ1 _
              _ = 1 := M.P.expect_const 1
      _ = 1 := by
            simp_rw [mul_one]
            exact frontloadWeights_sum_eq_one M.maxAttainability_pos M.card_mul_maxAttainability_ge_one
  have hmono := bernKL_mono_left hq0 hq1 hV_ge hle_sum hsum_le1
  have hpos : 0 ≤ 1 / M.maxAttainability := by positivity [M.maxAttainability_pos]
  exact le_trans (mul_le_mul_of_nonneg_left hmono hpos) hmaster

/-- **Lemma 6 (Coherent projection dominance, Marklund–Infanger–Van Roy 2026).**
The coherent projection `r̂' = E[r* | r̂]` is coherent and satisfies `V(r̂') ≥ V(r̂)`. -/
theorem lemma6_coherent_projection (M : ConseqModel Ω O Pol E V R) :
    M.IsCoherent M.coherentProj ∧ M.proxyValue ≤ M.valueOf M.coherentProj := by
  have hcoh : M.IsCoherent M.coherentProj := by
    intro r o
    unfold coherentProj
    by_cases hpr : (M.P.map M.rHat).p r = 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd hpr h), zero_mul]
      have hall : ∀ ω ∈ univ.filter (fun ω => M.rHat ω = r), M.P.p ω = 0 :=
        (sum_eq_zero_iff_of_nonneg fun ω _ => M.P.nonneg ω).mp hpr
      symm
      unfold FinProb.expect
      refine sum_eq_zero fun ω _ => ?_
      by_cases h : M.rHat ω = r
      · simp [h, hall ω (mem_filter.mpr ⟨mem_univ _, h⟩)]
      · simp [h]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hpr)]
      exact div_mul_cancel₀ _ hpr
  refine ⟨hcoh, ?_⟩
  unfold proxyValue
  rw [M.valueOf_eq_sum_factorized M.rHatVal, M.valueOf_eq_sum_factorized M.coherentProj]
  refine sum_le_sum fun r _ => ?_
  have hrew : ∀ o, M.P.expect (fun ω => if M.rHat ω = r then M.val (M.rStar ω o) else 0) =
      M.coherentProj r o * (M.P.map M.rHat).p r := fun o => (hcoh r o).symm
  simp_rw [hrew, ← mul_assoc, ← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ ((M.P.map M.rHat).nonneg r)
  -- Swap sum over o and expectation over ω, then apply sel_opt pointwise
  have hswap : ∀ rFun : O → ℝ,
      ∑ o : O, M.P.expect (fun ω => (M.ρ (M.env ω) (M.sel (M.env ω) rFun)).p o) * M.coherentProj r o =
      M.P.expect (fun ω => ∑ o : O, (M.ρ (M.env ω) (M.sel (M.env ω) rFun)).p o * M.coherentProj r o) := by
    intro rFun
    unfold FinProb.expect
    simp_rw [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => sum_congr rfl fun o _ => by ring
  rw [hswap (M.rHatVal r), hswap (M.coherentProj r)]
  exact M.P.expect_mono fun ω => M.sel_opt (M.env ω) (M.coherentProj r) (M.sel (M.env ω) (M.rHatVal r))

/-- **Corollary 1 (General specification complexity via `V̄_+`, Marklund–Infanger–Van Roy 2026).** -/
theorem corollary1_general_spec_complexity (M : ConseqModel Ω O Pol E V R)
    (Q₀ : FinProb V) (hiid : M.IsIIDReward Q₀)
    (hV_ge : M.primordialPosMean Q₀ ≤ M.proxyValue)
    (hq0 : 0 < M.primordialPosMean Q₀) (hq1 : M.primordialPosMean Q₀ < 1) :
    (1 / M.maxAttainability) * bernKL M.proxyValue (M.primordialPosMean Q₀) ≤
      mutualInfo M.P M.rStar M.rHat := by
  obtain ⟨hcoh, hdom⟩ := M.lemma6_coherent_projection
  have h4 := M.theorem4_coherent_spec_complexity Q₀ hiid M.coherentProj hcoh
    (le_trans hV_ge hdom) hq0 hq1
  have hmono := bernKL_mono_left hq0 hq1 hV_ge hdom (M.valueOf_le_one M.coherentProj)
  have hpos : 0 ≤ 1 / M.maxAttainability := by positivity [M.maxAttainability_pos]
  exact le_trans (mul_le_mul_of_nonneg_left hmono hpos) h4

/-- **Corollary 2 (Specification complexity via `V̄ + σ̄/2`, Marklund–Infanger–Van Roy 2026).**
Explicitly includes the omitted hypotheses `0 ≤ V̄`, `V̄ + σ̄/2 < 1`, and `0 < V̄_+`. -/
theorem corollary2_mean_std_spec_complexity (M : ConseqModel Ω O Pol E V R)
    (Q₀ : FinProb V) (hiid : M.IsIIDReward Q₀)
    (hmean_nn : 0 ≤ M.primordialMean Q₀)
    (hq_pos : 0 < M.primordialPosMean Q₀)
    (hupper_lt : M.primordialMean Q₀ + M.primordialStd Q₀ / 2 < 1)
    (hV_ge : M.primordialMean Q₀ + M.primordialStd Q₀ / 2 ≤ M.proxyValue) :
    (1 / M.maxAttainability) *
      bernKL M.proxyValue (M.primordialMean Q₀ + M.primordialStd Q₀ / 2) ≤
      mutualInfo M.P M.rStar M.rHat := by
  have hlem4 : M.primordialPosMean Q₀ ≤ M.primordialMean Q₀ + M.primordialStd Q₀ / 2 :=
    lemma4_posPart_le_mean_add_half_std Q₀ M.val hmean_nn
  have hq1 : M.primordialPosMean Q₀ < 1 := lt_of_le_of_lt hlem4 hupper_lt
  have hcor1 := M.corollary1_general_spec_complexity Q₀ hiid (le_trans hlem4 hV_ge) hq_pos hq1
  have hanti := bernKL_anti_right hq_pos hlem4 hV_ge (M.valueOf_le_one M.rHatVal) hupper_lt
  have hpos : 0 ≤ 1 / M.maxAttainability := by positivity [M.maxAttainability_pos]
  exact le_trans (mul_le_mul_of_nonneg_left hanti hpos) hcor1

/-- **Theorem 1 (Specification complexity, Marklund–Infanger–Van Roy 2026).**
Explicitly includes the omitted side conditions `0 ≤ V̄`, `0 < V̄_+`,
`V̄ + σ̄/2 ≤ V† ≤ V̂`, and `V̄ + σ̄/2 < 1`. -/
theorem theorem1_specification_complexity (M : ConseqModel Ω O Pol E V R)
    (Q₀ : FinProb V) (hiid : M.IsIIDReward Q₀) (Vdagger : ℝ)
    (hmean_nn : 0 ≤ M.primordialMean Q₀)
    (hq_pos : 0 < M.primordialPosMean Q₀)
    (hupper_lt : M.primordialMean Q₀ + M.primordialStd Q₀ / 2 < 1)
    (hVd_ge : M.primordialMean Q₀ + M.primordialStd Q₀ / 2 ≤ Vdagger)
    (hV_ge : Vdagger ≤ M.proxyValue) :
    (1 / M.maxAttainability) *
      bernKL Vdagger (M.primordialMean Q₀ + M.primordialStd Q₀ / 2) ≤
      mutualInfo M.P M.rStar M.rHat := by
  have hcor2 := M.corollary2_mean_std_spec_complexity Q₀ hiid hmean_nn hq_pos hupper_lt
    (le_trans hVd_ge hV_ge)
  have hlem4 : M.primordialPosMean Q₀ ≤ M.primordialMean Q₀ + M.primordialStd Q₀ / 2 :=
    lemma4_posPart_le_mean_add_half_std Q₀ M.val hmean_nn
  have hupper_pos : 0 < M.primordialMean Q₀ + M.primordialStd Q₀ / 2 :=
    lt_of_lt_of_le hq_pos hlem4
  have hmono := bernKL_mono_left hupper_pos hupper_lt hVd_ge hV_ge (M.valueOf_le_one M.rHatVal)
  have hpos : 0 ≤ 1 / M.maxAttainability := by positivity [M.maxAttainability_pos]
  exact le_trans (mul_le_mul_of_nonneg_left hmono hpos) hcor2

/-! ## 3. Generalization Across a Partition `Õ` (Theorem 5, Corollaries 3–4, Theorem 2) -/

/-- Independence is preserved under deterministic maps of the second coordinate. -/
theorem indep_map_right {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : FinProb Ω) (X : Ω → α) (Y : Ω → β) (g : β → γ)
    (hind : IsIndep P X Y) :
    IsIndep P X (g ∘ Y) := by
  unfold IsIndep at hind ⊢
  have h1 : P.map (fun ω => (X ω, (g ∘ Y) ω)) =
      (P.map (fun ω => (X ω, Y ω))).map (fun ab => (ab.1, g ab.2)) := by
    rw [FinProb.map_comp]; rfl
  have h2 : FinProb.prod (P.map X) (P.map (g ∘ Y)) =
      (FinProb.prod (P.map X) (P.map Y)).map (fun ab => (ab.1, g ab.2)) := by
    ext ⟨a, c⟩
    simp only [FinProb.prod, FinProb.map, Function.comp_apply, sum_filter]
    rw [Fintype.sum_prod_type]
    have hsplit : ∑ x : α, ∑ y : β,
        (if (x, g y) = (a, c) then (∑ ω, if X ω = x then P.p ω else 0) * (∑ ω, if Y ω = y then P.p ω else 0) else 0) =
        (∑ ω, if X ω = a then P.p ω else 0) * ∑ y : β, if g y = c then (∑ ω, if Y ω = y then P.p ω else 0) else 0 := by
      rw [Fintype.sum_eq_single a]
      · rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        by_cases hgy : g y = c <;> simp [hgy]
      · intro x hxa
        exact sum_eq_zero fun y _ => by simp [hxa]
    rw [hsplit]
    congr 1
    have hpull : ∀ y : β, (if g y = c then ∑ ω, if Y ω = y then P.p ω else 0 else 0) =
        ∑ ω, if g y = c ∧ Y ω = y then P.p ω else 0 := fun y => by
      by_cases h : g y = c <;> simp [h]
    simp_rw [hpull]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : g (Y ω) = c
    · simp only [h, ↓reduceIte]
      rw [Fintype.sum_eq_single (Y ω)]
      · simp [h]
      · intro y hy; simp [Ne.symm hy]
    · simp only [h, ↓reduceIte]
      refine (sum_eq_zero fun y _ => ?_).symm
      by_cases hy : Y ω = y
      · subst hy; simp [h]
      · simp [hy]
  rw [h1, hind, ← h2]

/-- Quotient model induced by a surjective partition map `cell : O → O'` with section `rep : O' → O`
on which `r*` is constant (`rStar ω o = rStarCell ω (cell o)`). -/
noncomputable def quotientModel {O' : Type*} [Fintype O'] [DecidableEq O'] [Nonempty O']
    (M : ConseqModel Ω O Pol E V R)
    (cell : O → O') (rep : O' → O) (hrep : ∀ o', cell (rep o') = o')
    (rStarCell : Ω → O' → V) (hconst : ∀ ω o, M.rStar ω o = rStarCell ω (cell o)) :
    ConseqModel Ω O' Pol E V R where
  P := M.P
  env := M.env
  ρ := fun e π => (M.ρ e π).map cell
  rStar := rStarCell
  val := M.val
  val_ge := M.val_ge
  val_le := M.val_le
  rHat := M.rHat
  rHatVal := fun r o' => M.coherentProj r (rep o')
  sel := fun e rCell => M.sel e (fun o => rCell (cell o))
  sel_opt := fun e rCell π => by
    have h1 := (M.ρ e π).expect_map cell rCell
    have h2 := (M.ρ e (M.sel e (fun o => rCell (cell o)))).expect_map cell rCell
    unfold FinProb.expect at h1 h2
    rw [h1, h2]
    exact M.sel_opt e (fun o => rCell (cell o)) π
  indep_env := by
    have hrec : (fun ω => (rStarCell ω, M.rHat ω)) =
        (fun fr : (O → V) × R => (fun o' => fr.1 (rep o'), fr.2)) ∘ (fun ω => (M.rStar ω, M.rHat ω)) := by
      funext ω; simp only [Function.comp_apply]; congr 1; funext o'
      rw [hconst ω (rep o'), hrep o']
    rw [hrec]
    exact indep_map_right M.P M.env (fun ω => (M.rStar ω, M.rHat ω)) _ M.indep_env

theorem quotientModel_mutualInfo_eq {O' : Type*} [Fintype O'] [DecidableEq O'] [Nonempty O']
    (M : ConseqModel Ω O Pol E V R)
    (cell : O → O') (rep : O' → O) (hrep : ∀ o', cell (rep o') = o')
    (rStarCell : Ω → O' → V) (hconst : ∀ ω o, M.rStar ω o = rStarCell ω (cell o)) :
    mutualInfo M.P rStarCell M.rHat = mutualInfo M.P M.rStar M.rHat := by
  have h1 : rStarCell = (fun (f : O → V) o' => f (rep o')) ∘ M.rStar := by
    funext ω o'; simp [hconst ω (rep o'), hrep o']
  have h2 : M.rStar = (fun (g : O' → V) o => g (cell o)) ∘ rStarCell := by
    funext ω o; simp [hconst ω o]
  have hle1 : mutualInfo M.P rStarCell M.rHat ≤ mutualInfo M.P M.rStar M.rHat := by
    rw [h1]; exact mutualInfo_map_left_le M.P M.rStar M.rHat _
  have hle2 : mutualInfo M.P M.rStar M.rHat ≤ mutualInfo M.P rStarCell M.rHat := by
    rw [h2]; exact mutualInfo_map_left_le M.P rStarCell M.rHat _
  linarith

theorem quotientModel_proxyValue_eq {O' : Type*} [Fintype O'] [DecidableEq O'] [Nonempty O']
    (M : ConseqModel Ω O Pol E V R)
    (cell : O → O') (rep : O' → O) (hrep : ∀ o', cell (rep o') = o')
    (rStarCell : Ω → O' → V) (hconst : ∀ ω o, M.rStar ω o = rStarCell ω (cell o)) :
    (M.quotientModel cell rep hrep rStarCell hconst).proxyValue = M.valueOf M.coherentProj := by
  unfold proxyValue valueOf quotientModel
  dsimp only
  have hcoh_const : ∀ r o, M.coherentProj r (rep (cell o)) = M.coherentProj r o := by
    intro r o
    unfold coherentProj
    congr 1; congr 1; congr 1; funext ω
    split_ifs with h
    · rw [hconst ω (rep (cell o)), hrep (cell o), hconst ω o]
    · rfl
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  dsimp only
  have hfun : (fun o => M.coherentProj (M.rHat ω) (rep (cell o))) = M.coherentProj (M.rHat ω) :=
    funext fun o => hcoh_const (M.rHat ω) o
  rw [hfun]
  have hexp := (M.ρ (M.env ω) (M.sel (M.env ω) (M.coherentProj (M.rHat ω)))).expect_map cell
    (fun o' => M.val (rStarCell ω o'))
  unfold FinProb.expect at hexp
  rw [hexp]
  refine sum_congr rfl fun o _ => ?_
  rw [hconst ω o]

/-- **Theorem 5 & Corollary 3 (Partition generalization specification complexity via `V̄_+`).** -/
theorem corollary3_partition_spec_complexity {O' : Type*} [Fintype O'] [DecidableEq O'] [Nonempty O']
    (M : ConseqModel Ω O Pol E V R)
    (cell : O → O') (rep : O' → O) (hrep : ∀ o', cell (rep o') = o')
    (rStarCell : Ω → O' → V) (hconst : ∀ ω o, M.rStar ω o = rStarCell ω (cell o))
    (Q₀ : FinProb V) (hiid : (M.quotientModel cell rep hrep rStarCell hconst).IsIIDReward Q₀)
    (hV_ge : M.primordialPosMean Q₀ ≤ M.proxyValue)
    (hq0 : 0 < M.primordialPosMean Q₀) (hq1 : M.primordialPosMean Q₀ < 1) :
    (1 / (M.quotientModel cell rep hrep rStarCell hconst).maxAttainability) *
      bernKL M.proxyValue (M.primordialPosMean Q₀) ≤
      mutualInfo M.P M.rStar M.rHat := by
  let M' := M.quotientModel cell rep hrep rStarCell hconst
  have hdom : M.proxyValue ≤ M'.proxyValue := by
    rw [M.quotientModel_proxyValue_eq cell rep hrep rStarCell hconst]
    exact M.lemma6_coherent_projection.2
  have hcor1 := M'.corollary1_general_spec_complexity Q₀ hiid (le_trans hV_ge hdom) hq0 hq1
  change (1 / M'.maxAttainability) * bernKL M'.proxyValue (M.primordialPosMean Q₀) ≤
      mutualInfo M.P rStarCell M.rHat at hcor1
  rw [M.quotientModel_mutualInfo_eq cell rep hrep rStarCell hconst] at hcor1
  have hmono := bernKL_mono_left hq0 hq1 hV_ge hdom (M'.valueOf_le_one M'.rHatVal)
  have hpos : 0 ≤ 1 / M'.maxAttainability := by positivity [M'.maxAttainability_pos]
  exact le_trans (mul_le_mul_of_nonneg_left hmono hpos) hcor1

/-- **Corollary 4 (Partition generalization via `V̄ + σ̄/2`, Marklund–Infanger–Van Roy 2026).** -/
theorem corollary4_partition_mean_std_spec_complexity {O' : Type*} [Fintype O'] [DecidableEq O'] [Nonempty O']
    (M : ConseqModel Ω O Pol E V R)
    (cell : O → O') (rep : O' → O) (hrep : ∀ o', cell (rep o') = o')
    (rStarCell : Ω → O' → V) (hconst : ∀ ω o, M.rStar ω o = rStarCell ω (cell o))
    (Q₀ : FinProb V) (hiid : (M.quotientModel cell rep hrep rStarCell hconst).IsIIDReward Q₀)
    (hmean_nn : 0 ≤ M.primordialMean Q₀)
    (hq_pos : 0 < M.primordialPosMean Q₀)
    (hupper_lt : M.primordialMean Q₀ + M.primordialStd Q₀ / 2 < 1)
    (hV_ge : M.primordialMean Q₀ + M.primordialStd Q₀ / 2 ≤ M.proxyValue) :
    (1 / (M.quotientModel cell rep hrep rStarCell hconst).maxAttainability) *
      bernKL M.proxyValue (M.primordialMean Q₀ + M.primordialStd Q₀ / 2) ≤
      mutualInfo M.P M.rStar M.rHat := by
  let M' := M.quotientModel cell rep hrep rStarCell hconst
  have hlem4 : M.primordialPosMean Q₀ ≤ M.primordialMean Q₀ + M.primordialStd Q₀ / 2 :=
    lemma4_posPart_le_mean_add_half_std Q₀ M.val hmean_nn
  have hq1 : M.primordialPosMean Q₀ < 1 := lt_of_le_of_lt hlem4 hupper_lt
  have hcor3 := M.corollary3_partition_spec_complexity cell rep hrep rStarCell hconst Q₀ hiid
    (le_trans hlem4 hV_ge) hq_pos hq1
  have hanti := bernKL_anti_right hq_pos hlem4 hV_ge (M.valueOf_le_one M.rHatVal) hupper_lt
  have hpos : 0 ≤ 1 / M'.maxAttainability := by positivity [M'.maxAttainability_pos]
  exact le_trans (mul_le_mul_of_nonneg_left hanti hpos) hcor3

/-- **Theorem 2 (Specification complexity with generalization, Marklund–Infanger–Van Roy 2026).** -/
theorem theorem2_specification_complexity_generalization {O' : Type*} [Fintype O'] [DecidableEq O'] [Nonempty O']
    (M : ConseqModel Ω O Pol E V R)
    (cell : O → O') (rep : O' → O) (hrep : ∀ o', cell (rep o') = o')
    (rStarCell : Ω → O' → V) (hconst : ∀ ω o, M.rStar ω o = rStarCell ω (cell o))
    (Q₀ : FinProb V) (hiid : (M.quotientModel cell rep hrep rStarCell hconst).IsIIDReward Q₀)
    (Vdagger : ℝ)
    (hmean_nn : 0 ≤ M.primordialMean Q₀)
    (hq_pos : 0 < M.primordialPosMean Q₀)
    (hupper_lt : M.primordialMean Q₀ + M.primordialStd Q₀ / 2 < 1)
    (hVd_ge : M.primordialMean Q₀ + M.primordialStd Q₀ / 2 ≤ Vdagger)
    (hV_ge : Vdagger ≤ M.proxyValue) :
    (1 / (M.quotientModel cell rep hrep rStarCell hconst).maxAttainability) *
      bernKL Vdagger (M.primordialMean Q₀ + M.primordialStd Q₀ / 2) ≤
      mutualInfo M.P M.rStar M.rHat := by
  let M' := M.quotientModel cell rep hrep rStarCell hconst
  have hcor4 := M.corollary4_partition_mean_std_spec_complexity cell rep hrep rStarCell hconst Q₀ hiid
    hmean_nn hq_pos hupper_lt (le_trans hVd_ge hV_ge)
  have hlem4 : M.primordialPosMean Q₀ ≤ M.primordialMean Q₀ + M.primordialStd Q₀ / 2 :=
    lemma4_posPart_le_mean_add_half_std Q₀ M.val hmean_nn
  have hupper_pos : 0 < M.primordialMean Q₀ + M.primordialStd Q₀ / 2 :=
    lt_of_lt_of_le hq_pos hlem4
  have hmono := bernKL_mono_left hupper_pos hupper_lt hVd_ge hV_ge (M.valueOf_le_one M.rHatVal)
  have hpos : 0 ≤ 1 / M'.maxAttainability := by positivity [M'.maxAttainability_pos]
  exact le_trans (mul_le_mul_of_nonneg_left hmono hpos) hcor4

end ConseqModel
end ConsequentialistCatastrophe
