import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# ConsequentialistCatastrophe.Core

Foundational finite probability, discrete information theory (KL divergence,
Bernoulli KL, Shannon entropy, mutual information, data processing inequality),
and the core mathematical lemmas of Marklund, Infanger, & Van Roy (2026),
*"Consequentialist Objectives and Catastrophe"* (arXiv:2603.15017v3):

* **Lemma 1** (`lemma1_kl_decomposition`): KL decomposition against a product distribution.
* **Lemma 2** (`lemma2_frontloading`): Frontloading upper bound for bounded probability weights.
* **Lemma 3** (`lemma3_posPart_le_mean_variance`): `E[max(X,0)] ≤ (μ + √(μ² + σ²)) / 2`.
* **Lemma 4** (`lemma4_posPart_le_mean_add_half_std`): For `μ ≥ 0`, `E[max(X,0)] ≤ μ + σ / 2`.
* **Theorem 6** (`theorem6_fixed_length_communication`): Fixed-length `k`-bit message bound.
-/

open scoped BigOperators
open Finset

namespace ConsequentialistCatastrophe

/-! ## 1. Finite Probability Spaces -/

/-- A probability mass function on a finite type `Ω`. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  sum_eq_one : ∑ ω, p ω = 1

namespace FinProb

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]

@[ext]
theorem ext {P Q : FinProb Ω} (h : ∀ ω, P.p ω = Q.p ω) : P = Q := by
  cases P; cases Q; simp only [mk.injEq]; funext ω; exact h ω

theorem le_one (P : FinProb Ω) (ω : Ω) : P.p ω ≤ 1 := by
  rw [← P.sum_eq_one]
  exact single_le_sum (fun x _ => P.nonneg x) (mem_univ ω)

/-- Expectation of a real-valued random variable. -/
def expect (P : FinProb Ω) (X : Ω → ℝ) : ℝ := ∑ ω, P.p ω * X ω

/-- Variance of a real-valued random variable. -/
def variance (P : FinProb Ω) (X : Ω → ℝ) : ℝ :=
  P.expect (fun ω => (X ω - P.expect X) ^ 2)

theorem expect_const (P : FinProb Ω) (c : ℝ) : P.expect (fun _ => c) = c := by
  unfold expect
  rw [← sum_mul, P.sum_eq_one, one_mul]

theorem expect_add (P : FinProb Ω) (X Y : Ω → ℝ) :
    P.expect (fun ω => X ω + Y ω) = P.expect X + P.expect Y := by
  unfold expect
  simp_rw [mul_add, sum_add_distrib]

theorem expect_sub (P : FinProb Ω) (X Y : Ω → ℝ) :
    P.expect (fun ω => X ω - Y ω) = P.expect X - P.expect Y := by
  unfold expect
  simp_rw [mul_sub, sum_sub_distrib]

theorem expect_smul (P : FinProb Ω) (c : ℝ) (X : Ω → ℝ) :
    P.expect (fun ω => c * X ω) = c * P.expect X := by
  unfold expect
  rw [mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  ring

theorem expect_mono (P : FinProb Ω) {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) :
    P.expect X ≤ P.expect Y := by
  unfold expect
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.nonneg ω)

theorem expect_nonneg (P : FinProb Ω) {X : Ω → ℝ} (h : ∀ ω, 0 ≤ X ω) :
    0 ≤ P.expect X := by
  unfold expect
  exact sum_nonneg fun ω _ => mul_nonneg (P.nonneg ω) (h ω)

theorem variance_nonneg (P : FinProb Ω) (X : Ω → ℝ) : 0 ≤ P.variance X :=
  P.expect_nonneg fun _ => sq_nonneg _

theorem expect_sq_eq_mean_sq_add_variance (P : FinProb Ω) (X : Ω → ℝ) :
    P.expect (fun ω => (X ω) ^ 2) = (P.expect X) ^ 2 + P.variance X := by
  unfold variance expect
  have h1 : ∀ ω, P.p ω * (X ω - ∑ x, P.p x * X x) ^ 2 =
      P.p ω * (X ω) ^ 2 - 2 * (∑ x, P.p x * X x) * (P.p ω * X ω) +
      (∑ x, P.p x * X x) ^ 2 * P.p ω := fun ω => by ring
  simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, P.sum_eq_one, mul_one]
  ring

/-- Cauchy–Schwarz for finite expectations: `(E[|X|])² ≤ E[X²]`. -/
theorem expect_abs_sq_le_expect_sq (P : FinProb Ω) (X : Ω → ℝ) :
    (P.expect (fun ω => |X ω|)) ^ 2 ≤ P.expect (fun ω => (X ω) ^ 2) := by
  have h := P.variance_nonneg (fun ω => |X ω|)
  have h2 := P.expect_sq_eq_mean_sq_add_variance (fun ω => |X ω|)
  have hsq : (fun ω => |X ω| ^ 2) = (fun ω => (X ω) ^ 2) := by
    funext ω; exact sq_abs (X ω)
  rw [hsq] at h2
  linarith

/-- Pushforward (marginal) distribution along a function `f : Ω → α`. -/
def map [DecidableEq α] (P : FinProb Ω) (f : Ω → α) : FinProb α where
  p a := ∑ ω ∈ univ.filter (fun ω => f ω = a), P.p ω
  nonneg a := sum_nonneg fun ω _ => P.nonneg ω
  sum_eq_one := by
    have h := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset Ω)) (t := (univ : Finset α))
      (g := f) (fun _ _ => mem_univ _) P.p
    rw [h, P.sum_eq_one]

theorem expect_map [DecidableEq α] (P : FinProb Ω) (f : Ω → α) (g : α → ℝ) :
    (P.map f).expect g = P.expect (fun ω => g (f ω)) := by
  unfold expect map
  simp only
  calc
    ∑ a, (∑ ω ∈ univ.filter (fun ω => f ω = a), P.p ω) * g a
      = ∑ a, ∑ ω ∈ univ.filter (fun ω => f ω = a), P.p ω * g (f ω) := by
          refine sum_congr rfl fun a _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun ω hω => ?_
          rw [(mem_filter.mp hω).2]
    _ = ∑ ω, P.p ω * g (f ω) :=
          Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f)
            (fun _ _ => mem_univ _) (fun ω => P.p ω * g (f ω))

theorem map_comp [DecidableEq α] [DecidableEq β]
    (P : FinProb Ω) (f : Ω → α) (g : α → β) :
    (P.map f).map g = P.map (g ∘ f) := by
  ext b
  simp only [map, Function.comp_apply, sum_filter]
  have h1 : ∀ a : α, (if g a = b then ∑ ω, if f ω = a then P.p ω else 0 else 0) =
      ∑ ω, if g a = b ∧ f ω = a then P.p ω else 0 := fun a => by
    by_cases h : g a = b <;> simp [h]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : g (f ω) = b
  · simp only [h, ↓reduceIte]
    rw [Fintype.sum_eq_single (f ω)]
    · simp [h]
    · intro a ha; simp [Ne.symm ha]
  · simp only [h, ↓reduceIte]
    refine sum_eq_zero fun a _ => ?_
    by_cases hfa : f ω = a
    · subst hfa; simp [h]
    · simp [hfa]

/-- Product distribution of two finite probability distributions. -/
def prod (P : FinProb α) (Q : FinProb β) : FinProb (α × β) where
  p ab := P.p ab.1 * Q.p ab.2
  nonneg ab := mul_nonneg (P.nonneg ab.1) (Q.nonneg ab.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, Q.sum_eq_one, mul_one, P.sum_eq_one]

/-- Product distribution of a finite family of distributions on `Fin T → α`. -/
def piProd {T : ℕ} (Q : Fin T → FinProb α) : FinProb (Fin T → α) where
  p x := ∏ t, (Q t).p (x t)
  nonneg x := prod_nonneg fun t _ => (Q t).nonneg (x t)
  sum_eq_one := by
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun t _ => (Q t).sum_eq_one

end FinProb

/-! ## 2. Discrete Information Theory (KL Divergence, Entropy, Mutual Information) -/

/-- The single-term KL summand `p * log (p / q)`, with convention `0 * log (0 / q) = 0`. -/
noncomputable def klTerm (p q : ℝ) : ℝ :=
  if p = 0 then 0 else p * Real.log (p / q)

/-- Absolute continuity `P ≪ Q` on a finite type. -/
def AbsCont {α : Type*} [Fintype α] (P Q : FinProb α) : Prop :=
  ∀ a, Q.p a = 0 → P.p a = 0

/-- Discrete KL divergence `d_KL(P ‖ Q)` in nats. -/
noncomputable def klDiv {α : Type*} [Fintype α] (P Q : FinProb α) : ℝ :=
  ∑ a, klTerm (P.p a) (Q.p a)

/-- Shannon entropy `H(P)` in nats. -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (P : FinProb α) : ℝ :=
  - ∑ a, if P.p a = 0 then 0 else P.p a * Real.log (P.p a)

/-- Discrete mutual information `I(X; Y)` in nats. -/
noncomputable def mutualInfo {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (P : FinProb Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  klDiv (P.map (fun ω => (X ω, Y ω))) (FinProb.prod (P.map X) (P.map Y))

/-- Bernoulli KL divergence `d_KL(Bern(p) ‖ Bern(q))` in nats. -/
noncomputable def bernKL (p q : ℝ) : ℝ :=
  klTerm p q + klTerm (1 - p) (1 - q)

/-- Conditional independence `X ⊥ Y | Z` on a finite probability space. -/
def IsCondIndep {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  ∀ x y z,
    (P.map (fun ω => (X ω, Y ω, Z ω))).p (x, y, z) * (P.map Z).p z =
    (P.map (fun ω => (X ω, Z ω))).p (x, z) * (P.map (fun ω => (Y ω, Z ω))).p (y, z)

/-! ### Elementary KL & Log-Sum Inequalities -/

theorem klTerm_zero_left (q : ℝ) : klTerm 0 q = 0 := by
  simp [klTerm]

theorem klTerm_ge_sub {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (habs : q = 0 → p = 0) :
    p - q ≤ klTerm p q := by
  unfold klTerm
  split_ifs with hp0
  · linarith
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hq_pos : 0 < q := lt_of_le_of_ne hq (fun h => hp0 (habs h.symm))
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
    have h1 : Real.log (q / p) = -Real.log (p / q) := by
      rw [Real.log_div hq_pos.ne' hp_pos.ne', Real.log_div hp_pos.ne' hq_pos.ne']; ring
    rw [h1] at hlog
    have h2 : p * (1 - q / p) ≤ p * Real.log (p / q) :=
      mul_le_mul_of_nonneg_left (by linarith) hp
    have h3 : p * (1 - q / p) = p - q := by field_simp [hp_pos.ne']
    linarith

theorem klTerm_eq_sub_iff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (habs : q = 0 → p = 0) :
    klTerm p q = p - q ↔ p = q := by
  constructor
  · intro heq
    unfold klTerm at heq
    split_ifs at heq with hp0
    · linarith
    · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
      have hq_pos : 0 < q := lt_of_le_of_ne hq (fun h => hp0 (habs h.symm))
      have hlog : Real.log (q / p) = q / p - 1 := by
        have h1 : Real.log (q / p) = -Real.log (p / q) := by
          rw [Real.log_div hq_pos.ne' hp_pos.ne', Real.log_div hp_pos.ne' hq_pos.ne']; ring
        have h2 : Real.log (p / q) = (p - q) / p := by
          rw [eq_div_iff hp_pos.ne']; linarith
        rw [h1, h2]; field_simp [hp_pos.ne']; ring
      have hqp : q / p = 1 := by
        by_contra hne
        have hlt := Real.log_lt_sub_one_of_pos (div_pos hq_pos hp_pos) hne
        linarith
      exact ((div_eq_one_iff_eq hp_pos.ne').mp hqp).symm
  · rintro rfl
    unfold klTerm
    split_ifs with hp0
    · linarith
    · rw [div_self hp0, Real.log_one, mul_zero, sub_self]

/-- Gibbs' inequality: `0 ≤ d_KL(P ‖ Q)` whenever `P ≪ Q`. -/
theorem klDiv_nonneg {α : Type*} [Fintype α] {P Q : FinProb α} (habs : AbsCont P Q) :
    0 ≤ klDiv P Q := by
  unfold klDiv
  have h : ∑ a, (P.p a - Q.p a) ≤ ∑ a, klTerm (P.p a) (Q.p a) :=
    sum_le_sum fun a _ => klTerm_ge_sub (P.nonneg a) (Q.nonneg a) (habs a)
  rw [sum_sub_distrib, P.sum_eq_one, Q.sum_eq_one, sub_self] at h
  exact h

/-- `d_KL(P ‖ Q) = 0 ↔ P = Q` whenever `P ≪ Q`. -/
theorem klDiv_eq_zero_iff {α : Type*} [Fintype α] {P Q : FinProb α} (habs : AbsCont P Q) :
    klDiv P Q = 0 ↔ P = Q := by
  constructor
  · intro h0
    have hdiff : ∑ a, (klTerm (P.p a) (Q.p a) - (P.p a - Q.p a)) = 0 := by
      rw [sum_sub_distrib, sum_sub_distrib, P.sum_eq_one, Q.sum_eq_one, sub_self, sub_zero]
      exact h0
    have hnn : ∀ a ∈ (univ : Finset α), 0 ≤ klTerm (P.p a) (Q.p a) - (P.p a - Q.p a) :=
      fun a _ => sub_nonneg.mpr (klTerm_ge_sub (P.nonneg a) (Q.nonneg a) (habs a))
    have heq := (sum_eq_zero_iff_of_nonneg hnn).mp hdiff
    ext a
    exact (klTerm_eq_sub_iff (P.nonneg a) (Q.nonneg a) (habs a)).mp
      (sub_eq_zero.mp (heq a (mem_univ a)))
  · rintro rfl
    unfold klDiv
    refine sum_eq_zero fun a _ => ?_
    unfold klTerm
    split_ifs with h
    · rfl
    · rw [div_self h, Real.log_one, mul_zero]

/-- The log-sum inequality on a finite set `s`. -/
theorem logSumInequality {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (habs : ∀ i ∈ s, b i = 0 → a i = 0) :
    klTerm (∑ i ∈ s, a i) (∑ i ∈ s, b i) ≤ ∑ i ∈ s, klTerm (a i) (b i) := by
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  have hA : 0 ≤ A := sum_nonneg ha
  have hB : 0 ≤ B := sum_nonneg hb
  by_cases hA0 : A = 0
  · rw [hA0, klTerm_zero_left]
    have ha0 : ∀ i ∈ s, a i = 0 := (sum_eq_zero_iff_of_nonneg ha).mp hA0
    have hsum0 : ∑ i ∈ s, klTerm (a i) (b i) = 0 :=
      sum_eq_zero fun i hi => by rw [ha0 i hi, klTerm_zero_left]
    linarith
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hB_pos : 0 < B := by
      refine lt_of_le_of_ne hB fun hB0 => hA0 ?_
      have hb0 : ∀ i ∈ s, b i = 0 := (sum_eq_zero_iff_of_nonneg hb).mp hB0.symm
      exact sum_eq_zero fun i hi => habs i hi (hb0 i hi)
    have hstep : ∀ i ∈ s, a i * Real.log (A / B) + (a i - (A / B) * b i) ≤ klTerm (a i) (b i) := by
      intro i hi
      by_cases hai : a i = 0
      · rw [hai, klTerm_zero_left]; simp; exact mul_nonneg (div_nonneg hA hB) (hb i hi)
      · have hai_pos : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm hai)
        have hbi_pos : 0 < b i := lt_of_le_of_ne (hb i hi) (fun h => hai (habs i hi h.symm))
        have hbase := klTerm_ge_sub (div_nonneg (ha i hi) hA) (div_nonneg (hb i hi) hB)
          (fun h => by
            have : b i = 0 := (div_eq_zero_iff.mp h).resolve_right hB_pos.ne'
            rw [habs i hi this, zero_div])
        unfold klTerm at hbase ⊢
        rw [ite_eq_right_iff.mpr (fun h => absurd h (div_ne_zero hai hA_pos.ne'))] at hbase
        rw [ite_eq_right_iff.mpr (fun h => absurd h hai)]
        have hmul := mul_le_mul_of_nonneg_left hbase hA
        have hlhs : A * (a i / A - b i / B) = a i - (A / B) * b i := by
          field_simp [hA_pos.ne', hB_pos.ne']
        have hrhs : A * (a i / A * Real.log ((a i / A) / (b i / B))) =
            a i * Real.log (a i / b i) - a i * Real.log (A / B) := by
          have hdiv : (a i / A) / (b i / B) = (a i / b i) / (A / B) := by
            field_simp [hA_pos.ne', hB_pos.ne', hbi_pos.ne']
          rw [hdiv, Real.log_div (div_pos hai_pos hbi_pos).ne' (div_pos hA_pos hB_pos).ne']
          field_simp [hA_pos.ne']
        linarith
    have hsum := sum_le_sum hstep
    have hlhs_sum : ∑ i ∈ s, (a i * Real.log (A / B) + (a i - (A / B) * b i)) =
        A * Real.log (A / B) := by
      simp_rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
      have hAB : A - (A / B) * B = 0 := by field_simp [hB_pos.ne']; ring
      change A * Real.log (A / B) + (A - (A / B) * B) = A * Real.log (A / B)
      linarith
    change klTerm A B ≤ ∑ i ∈ s, klTerm (a i) (b i)
    unfold klTerm
    rw [ite_eq_right_iff.mpr (fun h => absurd h hA0)]
    rw [hlhs_sum] at hsum
    exact hsum

/-- Absolute continuity is preserved under pushforwards. -/
theorem absCont_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {P Q : FinProb α} (habs : AbsCont P Q) (f : α → β) :
    AbsCont (P.map f) (Q.map f) := by
  intro b hb
  simp only [FinProb.map] at hb ⊢
  have hq0 : ∀ a ∈ univ.filter (fun a => f a = b), Q.p a = 0 :=
    (sum_eq_zero_iff_of_nonneg fun a _ => Q.nonneg a).mp hb
  exact sum_eq_zero fun a ha => habs a (hq0 a ha)

/-- Data Processing Inequality for KL divergence. -/
theorem klDiv_map_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {P Q : FinProb α} (habs : AbsCont P Q) (f : α → β) :
    klDiv (P.map f) (Q.map f) ≤ klDiv P Q := by
  unfold klDiv FinProb.map
  simp only
  calc
    ∑ b, klTerm (∑ a ∈ univ.filter (fun a => f a = b), P.p a)
                (∑ a ∈ univ.filter (fun a => f a = b), Q.p a)
      ≤ ∑ b, ∑ a ∈ univ.filter (fun a => f a = b), klTerm (P.p a) (Q.p a) :=
        sum_le_sum fun b _ => logSumInequality _ _ _
          (fun a _ => P.nonneg a) (fun a _ => Q.nonneg a) (fun a _ h => habs a h)
    _ = ∑ a, klTerm (P.p a) (Q.p a) :=
        Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f)
          (fun _ _ => mem_univ _) (fun a => klTerm (P.p a) (Q.p a))

/-- Joint distribution is always absolutely continuous with respect to the product of marginals. -/
theorem absCont_joint_prod {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (P : FinProb Ω) (X : Ω → α) (Y : Ω → β) :
    AbsCont (P.map (fun ω => (X ω, Y ω))) (FinProb.prod (P.map X) (P.map Y)) := by
  intro ⟨a, b⟩ h
  simp only [FinProb.prod, FinProb.map, mul_eq_zero] at h ⊢
  rcases h with hx | hy
  · have h0 := (sum_eq_zero_iff_of_nonneg fun ω _ => P.nonneg ω).mp hx
    exact sum_eq_zero fun ω hω => h0 ω (mem_filter.mpr ⟨mem_univ _, (Prod.mk.inj (mem_filter.mp hω).2).1⟩)
  · have h0 := (sum_eq_zero_iff_of_nonneg fun ω _ => P.nonneg ω).mp hy
    exact sum_eq_zero fun ω hω => h0 ω (mem_filter.mpr ⟨mem_univ _, (Prod.mk.inj (mem_filter.mp hω).2).2⟩)

/-- Mutual information is always nonnegative. -/
theorem mutualInfo_nonneg {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (P : FinProb Ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ mutualInfo P X Y :=
  klDiv_nonneg (absCont_joint_prod P X Y)

/-- Data processing inequality for mutual information on the right argument. -/
theorem mutualInfo_map_right_le {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : FinProb Ω) (X : Ω → α) (Y : Ω → β) (g : β → γ) :
    mutualInfo P X (g ∘ Y) ≤ mutualInfo P X Y := by
  unfold mutualInfo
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
        refine sum_eq_zero fun y _ => ?_
        simp [hxa]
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
  rw [h1, h2]
  exact klDiv_map_le (absCont_joint_prod P X Y) _

/-- Symmetry of mutual information. -/
theorem mutualInfo_symm {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (P : FinProb Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfo P X Y = mutualInfo P Y X := by
  unfold mutualInfo klDiv
  refine Fintype.sum_equiv (Equiv.prodComm α β) _ _ fun ⟨a, b⟩ => ?_
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, FinProb.prod, FinProb.map]
  congr 1
  · congr 1; ext ω; simp [and_comm]
  · ring

/-- Data processing inequality for mutual information on the left argument. -/
theorem mutualInfo_map_left_le {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : FinProb Ω) (X : Ω → α) (Y : Ω → β) (f : α → γ) :
    mutualInfo P (f ∘ X) Y ≤ mutualInfo P X Y := by
  rw [mutualInfo_symm P (f ∘ X) Y, mutualInfo_symm P X Y]
  exact mutualInfo_map_right_le P Y X f

/-- Shannon entropy is nonnegative. -/
theorem shannonEntropy_nonneg {α : Type*} [Fintype α] (P : FinProb α) :
    0 ≤ shannonEntropy P := by
  unfold shannonEntropy
  rw [neg_nonneg]
  refine sum_nonpos fun a _ => ?_
  split_ifs with h
  · exact le_rfl
  · exact mul_nonpos_of_nonneg_of_nonpos (P.nonneg a)
      (Real.log_nonpos (P.nonneg a) (P.le_one a))

/-- Shannon entropy is bounded above by `log |α|`. -/
theorem shannonEntropy_le_log_card {α : Type*} [Fintype α] [Nonempty α] (P : FinProb α) :
    shannonEntropy P ≤ Real.log (Fintype.card α) := by
  let U : FinProb α := {
    p := fun _ => (1 : ℝ) / Fintype.card α
    nonneg := fun _ => by positivity
    sum_eq_one := by
      have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp [hcard]
  }
  have habs : AbsCont P U := by
    intro a ha
    have hpos : (0 : ℝ) < 1 / Fintype.card α := by positivity
    exact absurd ha hpos.ne'
  have hkl := klDiv_nonneg habs
  have heq : klDiv P U = Real.log (Fintype.card α) - shannonEntropy P := by
    unfold klDiv shannonEntropy klTerm
    have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    have hterm : ∀ a, (if P.p a = 0 then (0 : ℝ) else P.p a * Real.log (P.p a / (1 / Fintype.card α))) =
        (if P.p a = 0 then 0 else P.p a * Real.log (P.p a)) + P.p a * Real.log (Fintype.card α) := by
      intro a
      split_ifs with h
      · simp [h]
      · have hp : 0 < P.p a := lt_of_le_of_ne (P.nonneg a) (Ne.symm h)
        rw [div_div_eq_mul_div, div_one, Real.log_mul hp.ne' hcard.ne']
        ring
    simp_rw [U, hterm, sum_add_distrib, ← sum_mul, P.sum_eq_one, one_mul]
    ring
  linarith

/-- Mutual information is bounded above by the entropy of the left variable. -/
theorem mutualInfo_le_entropy_left {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (P : FinProb Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfo P X Y ≤ shannonEntropy (P.map X) := by
  unfold mutualInfo klDiv shannonEntropy
  set PXY := P.map (fun ω => (X ω, Y ω))
  set PX := P.map X
  set PY := P.map Y
  have hmargX : ∀ a, ∑ b, PXY.p (a, b) = PX.p a := by
    intro a
    simp only [PXY, PX, FinProb.map, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    by_cases hx : X ω = a
    · rw [if_pos hx, Fintype.sum_eq_single (Y ω)]
      · simp [hx]
      · intro b hb; simp [Ne.symm hb]
    · rw [if_neg hx]
      exact sum_eq_zero fun b _ => by simp [hx]
  have hle_y : ∀ a b, PXY.p (a, b) ≤ PY.p b := by
    intro a b
    simp only [PXY, PY, FinProb.map]
    exact sum_le_sum_of_subset_of_nonneg
      (fun ω hω => mem_filter.mpr ⟨mem_univ _, (Prod.mk.inj (mem_filter.mp hω).2).2⟩)
      (fun ω _ _ => P.nonneg ω)
  have hbound : ∑ ab : α × β, klTerm (PXY.p ab) ((FinProb.prod PX PY).p ab) ≤
      ∑ ab : α × β, if PXY.p ab = 0 then 0 else - (PXY.p ab * Real.log (PX.p ab.1)) := by
    refine sum_le_sum fun ⟨a, b⟩ _ => ?_
    unfold klTerm
    split_ifs with h0
    · exact le_rfl
    · have hp_pos : 0 < PXY.p (a, b) := lt_of_le_of_ne (PXY.nonneg _) (Ne.symm h0)
      have hy_pos : 0 < PY.p b := lt_of_lt_of_le hp_pos (hle_y a b)
      have hx_pos : 0 < PX.p a := by
        rw [← hmargX a]
        exact lt_of_lt_of_le hp_pos (single_le_sum (fun b' _ => PXY.nonneg (a, b')) (mem_univ b))
      simp only [FinProb.prod]
      have hlog : Real.log (PXY.p (a, b) / (PX.p a * PY.p b)) =
          Real.log (PXY.p (a, b) / PY.p b) - Real.log (PX.p a) := by
        rw [Real.log_div hp_pos.ne' (mul_pos hx_pos hy_pos).ne',
            Real.log_mul hx_pos.ne' hy_pos.ne',
            Real.log_div hp_pos.ne' hy_pos.ne']
        ring
      rw [hlog]
      have hle0 : Real.log (PXY.p (a, b) / PY.p b) ≤ 0 :=
        Real.log_nonpos (div_nonneg (PXY.nonneg _) (PY.nonneg _)) ((div_le_one hy_pos).mpr (hle_y a b))
      nlinarith
  have hsum_eq : (∑ ab : α × β, if PXY.p ab = 0 then (0 : ℝ) else -(PXY.p ab * Real.log (PX.p ab.1))) =
      - ∑ a, if PX.p a = 0 then 0 else PX.p a * Real.log (PX.p a) := by
    rw [Fintype.sum_prod_type, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases hxa : PX.p a = 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd hxa h), neg_zero]
      have hall : ∀ b, PXY.p (a, b) = 0 := fun b =>
        (sum_eq_zero_iff_of_nonneg fun b' _ => PXY.nonneg (a, b')).mp (hmargX a ▸ hxa) b (mem_univ b)
      exact sum_eq_zero fun b _ => by simp [hall b]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hxa)]
      have hterm : ∀ b, (if PXY.p (a, b) = 0 then (0 : ℝ) else -(PXY.p (a, b) * Real.log (PX.p a))) =
          -(PXY.p (a, b) * Real.log (PX.p a)) := by
        intro b; split_ifs with h0 <;> simp [h0]
      simp_rw [hterm, sum_neg_distrib, ← sum_mul, hmargX a]
  linarith

/-- Markov-chain Data Processing Inequality: if `X ⊥ Y | Z`, then `I(X; Y) ≤ I(X; Z)`. -/
theorem mutualInfo_data_processing_markov {Ω α β γ : Type*}
    [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hci : IsCondIndep P X Y Z) :
    mutualInfo P X Y ≤ mutualInfo P X Z := by
  have hle : mutualInfo P X Y ≤ mutualInfo P X (fun ω => (Y ω, Z ω)) :=
    mutualInfo_map_right_le P X (fun ω => (Y ω, Z ω)) Prod.fst
  have heq : mutualInfo P X (fun ω => (Y ω, Z ω)) = mutualInfo P X Z := by
    unfold mutualInfo klDiv
    set PXYZ := P.map (fun ω => (X ω, Y ω, Z ω))
    set PX := P.map X
    set PYZ := P.map (fun ω => (Y ω, Z ω))
    set PXZ := P.map (fun ω => (X ω, Z ω))
    set PZ := P.map Z
    have hmargXZ : ∀ x z, ∑ y, PXYZ.p (x, y, z) = PXZ.p (x, z) := by
      intro x z
      simp only [PXYZ, PXZ, FinProb.map, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun ω _ => ?_
      by_cases hxz : X ω = x ∧ Z ω = z
      · rw [if_pos (Prod.ext hxz.1 hxz.2), Fintype.sum_eq_single (Y ω)]
        · simp [hxz.1, hxz.2]
        · intro y hy; simp [Ne.symm hy]
      · rw [if_neg (fun h => hxz ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩)]
        refine sum_eq_zero fun y _ => ?_
        split_ifs with h
        · exfalso; exact hxz ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩
        · rfl
    have hstep : ∀ x y z,
        klTerm (PXYZ.p (x, y, z)) ((FinProb.prod PX PYZ).p (x, (y, z))) =
        if PXYZ.p (x, y, z) = 0 then 0 else PXYZ.p (x, y, z) * Real.log (PXZ.p (x, z) / (PX.p x * PZ.p z)) := by
      intro x y z
      unfold klTerm
      split_ifs with h0
      · rfl
      · have hp_pos : 0 < PXYZ.p (x, y, z) := lt_of_le_of_ne (PXYZ.nonneg _) (Ne.symm h0)
        have hpxz_pos : 0 < PXZ.p (x, z) := by
          rw [← hmargXZ x z]
          exact lt_of_lt_of_le hp_pos (single_le_sum (fun y' _ => PXYZ.nonneg (x, y', z)) (mem_univ y))
        have hpz_pos : 0 < PZ.p z := by
          have : PXZ.p (x, z) ≤ PZ.p z := by
            simp only [PXZ, PZ, FinProb.map]
            exact sum_le_sum_of_subset_of_nonneg
              (fun ω hω => mem_filter.mpr ⟨mem_univ _, (Prod.mk.inj (mem_filter.mp hω).2).2⟩)
              (fun ω _ _ => P.nonneg ω)
          linarith
        have hpx_pos : 0 < PX.p x := by
          have : PXZ.p (x, z) ≤ PX.p x := by
            simp only [PXZ, PX, FinProb.map]
            exact sum_le_sum_of_subset_of_nonneg
              (fun ω hω => mem_filter.mpr ⟨mem_univ _, (Prod.mk.inj (mem_filter.mp hω).2).1⟩)
              (fun ω _ _ => P.nonneg ω)
          linarith
        have hpyz_pos : 0 < PYZ.p (y, z) := by
          have : PXYZ.p (x, y, z) ≤ PYZ.p (y, z) := by
            simp only [PXYZ, PYZ, FinProb.map]
            exact sum_le_sum_of_subset_of_nonneg
              (fun ω hω => mem_filter.mpr ⟨mem_univ _, (Prod.mk.inj (mem_filter.mp hω).2).2⟩)
              (fun ω _ _ => P.nonneg ω)
          linarith
        have hci_xyz : PXYZ.p (x, y, z) * PZ.p z = PXZ.p (x, z) * PYZ.p (y, z) := hci x y z
        simp only [FinProb.prod]
        congr 2
        field_simp [hpx_pos.ne', hpyz_pos.ne', hpz_pos.ne']
        linarith
    have hL : ∑ a : α × (β × γ), klTerm (PXYZ.p a) ((FinProb.prod PX PYZ).p a) =
        ∑ x : α, ∑ y : β, ∑ z : γ, klTerm (PXYZ.p (x, y, z)) ((FinProb.prod PX PYZ).p (x, (y, z))) := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun x _ => Fintype.sum_prod_type _
    have hR : ∑ xz : α × γ, klTerm (PXZ.p xz) ((FinProb.prod PX PZ).p xz) =
        ∑ x : α, ∑ z : γ, klTerm (PXZ.p (x, z)) ((FinProb.prod PX PZ).p (x, z)) :=
      Fintype.sum_prod_type _
    rw [hL, hR]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    simp_rw [hstep x _ z]
    unfold klTerm
    by_cases hxz : PXZ.p (x, z) = 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd hxz h)]
      have hall : ∀ y, PXYZ.p (x, y, z) = 0 := fun y =>
        (sum_eq_zero_iff_of_nonneg fun y' _ => PXYZ.nonneg (x, y', z)).mp (hmargXZ x z ▸ hxz) y (mem_univ y)
      exact sum_eq_zero fun y _ => by simp [hall y]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hxz)]
      have hterm : ∀ y, (if PXYZ.p (x, y, z) = 0 then (0 : ℝ) else
          PXYZ.p (x, y, z) * Real.log (PXZ.p (x, z) / (PX.p x * PZ.p z))) =
          PXYZ.p (x, y, z) * Real.log (PXZ.p (x, z) / (PX.p x * PZ.p z)) := by
        intro y; split_ifs with h0 <;> simp [h0]
      simp_rw [hterm, ← sum_mul, hmargXZ x z, FinProb.prod]
  linarith

/-! ### Bernoulli KL Properties -/

theorem bernKL_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ bernKL p q := by
  unfold bernKL
  have h1 := klTerm_ge_sub hp0 hq0.le (fun h => absurd h hq0.ne')
  have h2 := klTerm_ge_sub (by linarith : 0 ≤ 1 - p) (by linarith : 0 ≤ 1 - q)
    (fun h => absurd h (by linarith : 1 - q ≠ 0))
  linarith

theorem bernKL_jensen_left {ι : Type*} (s : Finset ι) (w p : ι → ℝ) (q : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    bernKL (∑ i ∈ s, w i * p i) q ≤ ∑ i ∈ s, w i * bernKL (p i) q := by
  unfold bernKL
  have h1 := logSumInequality s (fun i => w i * p i) (fun i => w i * q)
    (fun i hi => mul_nonneg (hw i hi) (hp0 i hi))
    (fun i hi => mul_nonneg (hw i hi) hq0.le)
    (fun i hi h => by
      rcases mul_eq_zero.mp h with hw0 | hq0'
      · simp [hw0]
      · exact absurd hq0' hq0.ne')
  have h2 := logSumInequality s (fun i => w i * (1 - p i)) (fun i => w i * (1 - q))
    (fun i hi => mul_nonneg (hw i hi) (by linarith [hp1 i hi]))
    (fun i hi => mul_nonneg (hw i hi) (by linarith))
    (fun i hi h => by
      rcases mul_eq_zero.mp h with hw0 | hq1'
      · simp [hw0]
      · exact absurd hq1' (by linarith))
  have hqsum : ∑ i ∈ s, w i * q = q := by rw [← sum_mul, hsum, one_mul]
  have h1qsum : ∑ i ∈ s, w i * (1 - q) = 1 - q := by rw [← sum_mul, hsum, one_mul]
  have h1psum : ∑ i ∈ s, w i * (1 - p i) = 1 - ∑ i ∈ s, w i * p i := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, hsum]
  rw [hqsum] at h1
  rw [h1qsum, h1psum] at h2
  have hkl_scale : ∀ (wi x y : ℝ), 0 ≤ wi → 0 < y →
      klTerm (wi * x) (wi * y) = wi * klTerm x y := by
    intro wi x y hwi hy
    unfold klTerm
    by_cases hwi0 : wi = 0
    · simp [hwi0]
    · by_cases hx0 : x = 0
      · simp [hx0]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (mul_ne_zero hwi0 hx0)),
            ite_eq_right_iff.mpr (fun h => absurd h hx0),
            mul_div_mul_left x y hwi0, mul_assoc]
  have hrhs1 : ∑ i ∈ s, klTerm (w i * p i) (w i * q) = ∑ i ∈ s, w i * klTerm (p i) q :=
    sum_congr rfl fun i hi => hkl_scale (w i) (p i) q (hw i hi) hq0
  have hrhs2 : ∑ i ∈ s, klTerm (w i * (1 - p i)) (w i * (1 - q)) =
      ∑ i ∈ s, w i * klTerm (1 - p i) (1 - q) :=
    sum_congr rfl fun i hi => hkl_scale (w i) (1 - p i) (1 - q) (hw i hi) (by linarith)
  rw [hrhs1] at h1
  rw [hrhs2] at h2
  simp_rw [mul_add, sum_add_distrib]
  linarith

/-- For `q ≤ p₁ ≤ p₂ ≤ 1` with `0 < q < 1`, `bernKL p₁ q ≤ bernKL p₂ q`. -/
theorem bernKL_mono_left {p₁ p₂ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : q ≤ p₁) (hp12 : p₁ ≤ p₂) (hp2 : p₂ ≤ 1) :
    bernKL p₁ q ≤ bernKL p₂ q := by
  by_cases heq : q = p₂
  · have : p₁ = p₂ := le_antisymm hp12 (heq ▸ hqp)
    rw [this]
  · have hqlt : q < p₂ := lt_of_le_of_ne (le_trans hqp hp12) heq
    set t := (p₁ - q) / (p₂ - q)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hcomb : (1 - t) * q + t * p₂ = p₁ := by
      dsimp [t]; field_simp [(by linarith : p₂ - q ≠ 0)]; ring
    have hj := bernKL_jensen_left (univ : Finset (Fin 2))
      (fun i => if i = 0 then 1 - t else t)
      (fun i => if i = 0 then q else p₂) q
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_two])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      hq0 hq1
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hj
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h10] at hj
    rw [hcomb] at hj
    have hqq : bernKL q q = 0 := by
      unfold bernKL klTerm
      rw [ite_eq_right_iff.mpr (fun h => absurd h hq0.ne'),
          ite_eq_right_iff.mpr (fun h => absurd h (by linarith : 1 - q ≠ 0)),
          div_self hq0.ne', div_self (by linarith : 1 - q ≠ 0), Real.log_one]
      ring
    rw [hqq, mul_zero, zero_add] at hj
    have hnn : 0 ≤ bernKL p₂ q := bernKL_nonneg (by linarith) hp2 hq0 hq1
    nlinarith

/-- For `0 < q₁ ≤ q₂ ≤ p ≤ 1`, `bernKL p q₂ ≤ bernKL p q₁`. -/
theorem bernKL_anti_right {p q₁ q₂ : ℝ} (hq1 : 0 < q₁) (hq12 : q₁ ≤ q₂)
    (hq2p : q₂ ≤ p) (hp1 : p ≤ 1) (hq2_lt : q₂ < 1) :
    bernKL p q₂ ≤ bernKL p q₁ := by
  have hq1_lt : q₁ < 1 := lt_of_le_of_lt hq12 hq2_lt
  have hq2_pos : 0 < q₂ := lt_of_lt_of_le hq1 hq12
  have hp_pos : 0 < p := lt_of_lt_of_le hq2_pos hq2p
  by_cases hp_eq1 : p = 1
  · subst hp_eq1
    unfold bernKL klTerm
    simp only [one_ne_zero, ↓reduceIte, sub_self, one_mul]
    rw [Real.log_div one_ne_zero hq2_pos.ne', Real.log_div one_ne_zero hq1.ne']
    linarith [Real.log_le_log hq1 hq12]
  · have h1p_pos : 0 < 1 - p := lt_of_le_of_ne (by linarith) (fun h => hp_eq1 (by linarith))
    have hdiff_ge : bernKL q₂ q₁ ≤ bernKL p q₁ - bernKL p q₂ := by
      unfold bernKL klTerm
      have h1q2 : 1 - q₂ ≠ 0 := by linarith
      simp only [hq2_pos.ne', h1q2, hp_pos.ne', h1p_pos.ne', ↓reduceIte]
      have hlog1 : Real.log (p / q₁) - Real.log (p / q₂) = Real.log (q₂ / q₁) := by
        rw [Real.log_div hp_pos.ne' hq1.ne', Real.log_div hp_pos.ne' hq2_pos.ne',
            Real.log_div hq2_pos.ne' hq1.ne']; ring
      have hlog2 : Real.log ((1 - p) / (1 - q₁)) - Real.log ((1 - p) / (1 - q₂)) =
          Real.log ((1 - q₂) / (1 - q₁)) := by
        rw [Real.log_div h1p_pos.ne' (by linarith : 1 - q₁ ≠ 0),
            Real.log_div h1p_pos.ne' (by linarith : 1 - q₂ ≠ 0),
            Real.log_div (by linarith : 1 - q₂ ≠ 0) (by linarith : 1 - q₁ ≠ 0)]; ring
      have hlog_pos : 0 ≤ Real.log (q₂ / q₁) :=
        Real.log_nonneg ((one_le_div hq1).mpr hq12)
      have hlog_neg : Real.log ((1 - q₂) / (1 - q₁)) ≤ 0 :=
        Real.log_nonpos (div_nonneg (by linarith) (by linarith))
          ((div_le_one (by linarith : 0 < 1 - q₁)).mpr (by linarith))
      have hid : p * Real.log (p / q₁) + (1 - p) * Real.log ((1 - p) / (1 - q₁)) -
          (p * Real.log (p / q₂) + (1 - p) * Real.log ((1 - p) / (1 - q₂))) =
          p * Real.log (q₂ / q₁) + (1 - p) * Real.log ((1 - q₂) / (1 - q₁)) := by
        linarith [congrArg (p * ·) hlog1, congrArg ((1 - p) * ·) hlog2]
      rw [hid]
      nlinarith
    have hnn := bernKL_nonneg hq2_pos.le hq2_lt.le hq1 hq1_lt
    linarith

/-! ## 3. Paper Lemmas 1–4 and Theorem 6 (Marklund, Infanger, & Van Roy 2026) -/

/-- **Lemma 1 (KL decomposition, Marklund–Infanger–Van Roy 2026).**
For a random sequence `X : Ω → (Fin T → α)` and a product distribution `PY = piProd Q`
with `P_X ≪ P_Y`,
`d_KL(P_X ‖ P_Y) = ∑ t : Fin T, (d_KL(P_{X_t} ‖ Q_t) + I(X_t; X_{<t}))`,
where `X_{<t}` denotes the prefix `(fun s : Fin t => X ω ⟨s.1, ...⟩)`. -/
theorem lemma1_kl_decomposition {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    {T : ℕ} (P : FinProb Ω) (X : Ω → Fin T → α) (Q : Fin T → FinProb α)
    (habs : AbsCont (P.map X) (FinProb.piProd Q)) :
    klDiv (P.map X) (FinProb.piProd Q) =
      ∑ t : Fin T,
        (klDiv (P.map (fun ω => X ω t)) (Q t) +
         mutualInfo P (fun ω => X ω t) (fun ω (s : Fin t.1) => X ω ⟨s.1, lt_trans s.2 t.2⟩)) := by
  induction T with
  | zero =>
    have h0 : P.map X = FinProb.piProd Q := by
      ext x
      have hx : ∀ y : Fin 0 → α, y = x := fun y => funext fun i => i.elim0
      have h1 : (P.map X).p x = ∑ y : Fin 0 → α, (P.map X).p y := by
        rw [Fintype.sum_eq_single x (fun y h => absurd (hx y) h)]
      have h2 : (FinProb.piProd Q).p x = ∑ y : Fin 0 → α, (FinProb.piProd Q).p y := by
        rw [Fintype.sum_eq_single x (fun y h => absurd (hx y) h)]
      rw [h1, h2, (P.map X).sum_eq_one, (FinProb.piProd Q).sum_eq_one]
    rw [h0, (klDiv_eq_zero_iff (fun _ h => h)).mpr rfl]
    simp
  | succ n ih =>
    let pref : (Fin (n + 1) → α) → (Fin n → α) := fun x s => x s.castSucc
    let last : (Fin (n + 1) → α) → α := fun x => x (Fin.last n)
    let splitEquiv : (Fin (n + 1) → α) ≃ (α × (Fin n → α)) :=
      { toFun := fun x => (last x, pref x)
        invFun := fun p => Fin.snoc (α := fun _ => α) p.2 p.1
        left_inv := fun x => by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [last, Fin.snoc_last]
          · simp [pref, Fin.snoc_castSucc]
        right_inv := fun ⟨a, y⟩ => by
          refine Prod.ext ?_ ?_
          · simp [last, Fin.snoc_last]
          · funext j; simp [pref, Fin.snoc_castSucc] }
    have hpref_abs : AbsCont (P.map (fun ω => pref (X ω))) (FinProb.piProd (fun s => Q s.castSucc)) := by
      have h1 : P.map (fun ω => pref (X ω)) = (P.map X).map pref := (FinProb.map_comp P X pref).symm
      have h2 : FinProb.piProd (fun s => Q s.castSucc) = (FinProb.piProd Q).map pref := by
        ext y
        simp only [FinProb.map, FinProb.piProd]
        have hbij : ∑ x ∈ univ.filter (fun x : Fin (n + 1) → α => pref x = y), ∏ t, (Q t).p (x t) =
            ∑ a : α, ∏ t : Fin (n + 1), (Q t).p (Fin.snoc (α := fun _ => α) y a t) := by
          refine sum_bij (fun x _ => last x) (fun _ _ => mem_univ _) ?_ ?_ ?_
          · intro x₁ hx₁ x₂ hx₂ heq
            have h1' := (mem_filter.mp hx₁).2
            have h2' := (mem_filter.mp hx₂).2
            exact splitEquiv.injective (Prod.ext heq (h1'.trans h2'.symm))
          · intro a _
            refine ⟨Fin.snoc (α := fun _ => α) y a, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [last, Fin.snoc_last]⟩
            funext j; simp [pref, Fin.snoc_castSucc]
          · intro x hx
            have hxy : x = Fin.snoc (α := fun _ => α) y (last x) := by
              have hfx := (mem_filter.mp hx).2
              exact (splitEquiv.left_inv x).symm.trans (by dsimp [splitEquiv]; rw [hfx])
            conv_lhs => rw [hxy]
        rw [hbij]
        simp_rw [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, ← mul_sum,
                 (Q (Fin.last n)).sum_eq_one, mul_one]
      rw [h1, h2]
      exact absCont_map habs pref
    have hchain : klDiv (P.map X) (FinProb.piProd Q) =
        klDiv (P.map (fun ω => pref (X ω))) (FinProb.piProd (fun s => Q s.castSucc)) +
        klDiv (P.map (fun ω => last (X ω))) (Q (Fin.last n)) +
        mutualInfo P (fun ω => last (X ω)) (fun ω => pref (X ω)) := by
      set PX := P.map X
      set Ppref := P.map (fun ω => pref (X ω))
      set Plast := P.map (fun ω => last (X ω))
      set Pjoint := P.map (fun ω => (last (X ω), pref (X ω)))
      have hjoint_eq : ∀ x, Pjoint.p (last x, pref x) = PX.p x := by
        intro x
        simp only [Pjoint, PX, FinProb.map]
        congr 1; ext ω; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => splitEquiv.injective h, fun h => by rw [h]⟩
      have hpi_eq : ∀ x, (FinProb.piProd Q).p x =
          (Q (Fin.last n)).p (last x) * (FinProb.piProd (fun s => Q s.castSucc)).p (pref x) := by
        intro x
        simp only [FinProb.piProd, Fin.prod_univ_castSucc, pref, last]
        ring
      have hmarg_pref : ∀ y, ∑ a, Pjoint.p (a, y) = Ppref.p y := by
        intro y
        simp only [Pjoint, Ppref, FinProb.map, sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun ω _ => ?_
        by_cases hy : pref (X ω) = y
        · rw [if_pos hy, Fintype.sum_eq_single (last (X ω))]
          · simp [hy]
          · intro a ha; simp [Ne.symm ha]
        · rw [if_neg hy]
          exact sum_eq_zero fun a _ => by simp [hy]
      have hmarg_last : ∀ a, ∑ y, Pjoint.p (a, y) = Plast.p a := by
        intro a
        simp only [Pjoint, Plast, FinProb.map, sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun ω _ => ?_
        by_cases ha : last (X ω) = a
        · rw [if_pos ha, Fintype.sum_eq_single (pref (X ω))]
          · simp [ha]
          · intro y hy; simp [Ne.symm hy]
        · rw [if_neg ha]
          exact sum_eq_zero fun y _ => by simp [ha]
      have hlhs : klDiv PX (FinProb.piProd Q) =
          ∑ p : α × (Fin n → α),
            klTerm (Pjoint.p p) ((Q (Fin.last n)).p p.1 * (FinProb.piProd (fun s => Q s.castSucc)).p p.2) := by
        unfold klDiv
        refine Fintype.sum_equiv splitEquiv _ _ fun x => ?_
        simp only [splitEquiv, Equiv.coe_fn_mk, hjoint_eq x, hpi_eq x]
      have hterm_split : ∀ (p : α × (Fin n → α)),
          klTerm (Pjoint.p p) ((Q (Fin.last n)).p p.1 * (FinProb.piProd (fun s => Q s.castSucc)).p p.2) =
          (if Pjoint.p p = 0 then 0 else Pjoint.p p * Real.log (Ppref.p p.2 / (FinProb.piProd (fun s => Q s.castSucc)).p p.2)) +
          (if Pjoint.p p = 0 then 0 else Pjoint.p p * Real.log (Plast.p p.1 / (Q (Fin.last n)).p p.1)) +
          klTerm (Pjoint.p p) ((FinProb.prod Plast Ppref).p p) := by
        intro ⟨a, y⟩
        unfold klTerm
        split_ifs with h0
        · ring
        · have hp_pos : 0 < Pjoint.p (a, y) := lt_of_le_of_ne (Pjoint.nonneg _) (Ne.symm h0)
          have hpref_pos : 0 < Ppref.p y := by
            rw [← hmarg_pref y]
            exact lt_of_lt_of_le hp_pos (single_le_sum (fun a' _ => Pjoint.nonneg (a', y)) (mem_univ a))
          have hlast_pos : 0 < Plast.p a := by
            rw [← hmarg_last a]
            exact lt_of_lt_of_le hp_pos (single_le_sum (fun y' _ => Pjoint.nonneg (a, y')) (mem_univ y))
          have hx_pos : 0 < PX.p (Fin.snoc (α := fun _ => α) y a) := by
            have hje := hjoint_eq (Fin.snoc (α := fun _ => α) y a)
            have hsn : pref (Fin.snoc (α := fun _ => α) y a) = y :=
              funext fun s => Fin.snoc_castSucc (α := fun _ => α) a y s
            have hls : last (Fin.snoc (α := fun _ => α) y a) = a :=
              Fin.snoc_last (α := fun _ => α) a y
            rw [hsn, hls] at hje
            linarith
          have hpi_pos : 0 < (FinProb.piProd Q).p (Fin.snoc (α := fun _ => α) y a) :=
            lt_of_le_of_ne ((FinProb.piProd Q).nonneg _) (fun h => hx_pos.ne' (habs _ h.symm))
          have hpi_split := hpi_eq (Fin.snoc (α := fun _ => α) y a)
          have hsn : pref (Fin.snoc (α := fun _ => α) y a) = y :=
            funext fun s => Fin.snoc_castSucc (α := fun _ => α) a y s
          have hls : last (Fin.snoc (α := fun _ => α) y a) = a :=
            Fin.snoc_last (α := fun _ => α) a y
          rw [hsn, hls] at hpi_split
          have hq_last_pos : 0 < (Q (Fin.last n)).p a := by
            rcases lt_or_eq_of_le ((Q (Fin.last n)).nonneg a) with h | h
            · exact h
            · rw [← h, zero_mul] at hpi_split; linarith
          have hq_pref_pos : 0 < (FinProb.piProd (fun s => Q s.castSucc)).p y := by
            rcases lt_or_eq_of_le ((FinProb.piProd (fun s => Q s.castSucc)).nonneg y) with h | h
            · exact h
            · rw [← h, mul_zero] at hpi_split; linarith
          simp only [FinProb.prod]
          rw [Real.log_div hp_pos.ne' (mul_pos hq_last_pos hq_pref_pos).ne',
              Real.log_mul hq_last_pos.ne' hq_pref_pos.ne',
              Real.log_div hpref_pos.ne' hq_pref_pos.ne',
              Real.log_div hlast_pos.ne' hq_last_pos.ne',
              Real.log_div hp_pos.ne' (mul_pos hlast_pos hpref_pos).ne',
              Real.log_mul hlast_pos.ne' hpref_pos.ne']
          ring
      have hsum1 : (∑ p : α × (Fin n → α),
          if Pjoint.p p = 0 then (0 : ℝ) else Pjoint.p p * Real.log (Ppref.p p.2 / (FinProb.piProd (fun s => Q s.castSucc)).p p.2)) =
          klDiv Ppref (FinProb.piProd (fun s => Q s.castSucc)) := by
        rw [Fintype.sum_prod_type, sum_comm]
        unfold klDiv
        refine sum_congr rfl fun y _ => ?_
        unfold klTerm
        by_cases hy0 : Ppref.p y = 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd hy0 h)]
          have hall : ∀ a, Pjoint.p (a, y) = 0 := fun a =>
            (sum_eq_zero_iff_of_nonneg fun a' _ => Pjoint.nonneg (a', y)).mp (hmarg_pref y ▸ hy0) a (mem_univ a)
          exact sum_eq_zero fun a _ => by simp [hall a]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hy0)]
          have ht : ∀ a, (if Pjoint.p (a, y) = 0 then (0 : ℝ) else
              Pjoint.p (a, y) * Real.log (Ppref.p y / (FinProb.piProd (fun s => Q s.castSucc)).p y)) =
              Pjoint.p (a, y) * Real.log (Ppref.p y / (FinProb.piProd (fun s => Q s.castSucc)).p y) := by
            intro a; split_ifs with h0 <;> simp [h0]
          simp_rw [ht, ← sum_mul, hmarg_pref y]
      have hsum2 : (∑ p : α × (Fin n → α),
          if Pjoint.p p = 0 then (0 : ℝ) else Pjoint.p p * Real.log (Plast.p p.1 / (Q (Fin.last n)).p p.1)) =
          klDiv Plast (Q (Fin.last n)) := by
        rw [Fintype.sum_prod_type]
        unfold klDiv
        refine sum_congr rfl fun a _ => ?_
        unfold klTerm
        by_cases ha0 : Plast.p a = 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd ha0 h)]
          have hall : ∀ y, Pjoint.p (a, y) = 0 := fun y =>
            (sum_eq_zero_iff_of_nonneg fun y' _ => Pjoint.nonneg (a, y')).mp (hmarg_last a ▸ ha0) y (mem_univ y)
          exact sum_eq_zero fun y _ => by simp [hall y]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h ha0)]
          have ht : ∀ y, (if Pjoint.p (a, y) = 0 then (0 : ℝ) else
              Pjoint.p (a, y) * Real.log (Plast.p a / (Q (Fin.last n)).p a)) =
              Pjoint.p (a, y) * Real.log (Plast.p a / (Q (Fin.last n)).p a) := by
            intro y; split_ifs with h0 <;> simp [h0]
          simp_rw [ht, ← sum_mul, hmarg_last a]
      rw [hlhs]
      simp_rw [hterm_split, sum_add_distrib]
      rw [hsum1, hsum2]
      rfl
    rw [hchain, ih (fun ω => pref (X ω)) (fun s => Q s.castSucc) hpref_abs, Fin.sum_univ_castSucc]
    dsimp only [pref, last]
    have hsum_eq :
        ∑ x : Fin n, (klDiv (P.map fun ω => X ω x.castSucc) (Q x.castSucc) +
          mutualInfo P (fun ω => X ω x.castSucc) (fun ω (s : Fin x.1) => X ω (⟨s.1, lt_trans s.2 x.2⟩ : Fin n).castSucc)) =
        ∑ x : Fin n, (klDiv (P.map fun ω => X ω x.castSucc) (Q x.castSucc) +
          mutualInfo P (fun ω => X ω x.castSucc) (fun ω (s : Fin x.castSucc.1) => X ω ⟨s.1, lt_trans s.2 x.castSucc.2⟩)) :=
      rfl
    have hlast_eq :
        mutualInfo P (fun ω => X ω (Fin.last n)) (fun ω (s : Fin n) => X ω s.castSucc) =
        mutualInfo P (fun ω => X ω (Fin.last n)) (fun ω (s : Fin (Fin.last n).1) => X ω ⟨s.1, lt_trans s.2 (Fin.last n).2⟩) :=
      rfl
    rw [hsum_eq, hlast_eq]
    ring

/-- Immediate corollary of Lemma 1: KL to a product distribution is at least the sum of marginal KLs. -/
theorem lemma1_kl_ge_sum_marginals {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    {T : ℕ} (P : FinProb Ω) (X : Ω → Fin T → α) (Q : Fin T → FinProb α)
    (habs : AbsCont (P.map X) (FinProb.piProd Q)) :
    ∑ t : Fin T, klDiv (P.map (fun ω => X ω t)) (Q t) ≤ klDiv (P.map X) (FinProb.piProd Q) := by
  rw [lemma1_kl_decomposition P X Q habs]
  refine sum_le_sum fun t _ => ?_
  linarith [mutualInfo_nonneg P (fun ω => X ω t) (fun ω (s : Fin t.1) => X ω ⟨s.1, lt_trans s.2 t.2⟩)]

/-- Canonical frontloaded probability weights on `Fin m` with per-coordinate cap `q ∈ (0, 1]`. -/
noncomputable def frontloadWeights (m : ℕ) (q : ℝ) (t : Fin m) : ℝ :=
  let T := Nat.floor (1 / q)
  if t.1 < T then q
  else if t.1 = T then 1 - q * T
  else 0

theorem frontloadWeights_nonneg (m : ℕ) {q : ℝ} (hq : 0 < q) (t : Fin m) :
    0 ≤ frontloadWeights m q t := by
  unfold frontloadWeights
  dsimp only
  split_ifs with h1 h2
  · exact hq.le
  · have hfl : (Nat.floor (1 / q) : ℝ) ≤ 1 / q := Nat.floor_le (by positivity)
    have : q * (Nat.floor (1 / q) : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hfl hq.le
      rwa [mul_one_div_cancel hq.ne'] at this
    linarith
  · exact le_rfl

theorem frontloadWeights_sum_eq_one {m : ℕ} {q : ℝ} (hq : 0 < q) (hm : 1 ≤ (m : ℝ) * q) :
    ∑ t : Fin m, frontloadWeights m q t = 1 := by
  set T := Nat.floor (1 / q) with hT_def
  have hT_le_div : (T : ℝ) ≤ 1 / q := Nat.floor_le (by positivity)
  have hT_le_m : T ≤ m := by
    have : (T : ℝ) ≤ m := by
      have h1 : (T : ℝ) * q ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hT_le_div hq.le
        rwa [one_div_mul_cancel hq.ne'] at this
      nlinarith
    exact Nat.cast_le.mp this
  by_cases hTm : T = m
  · have hqT : q * (T : ℝ) = 1 := by
      have h1 : q * (T : ℝ) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hT_le_div hq.le
        rwa [mul_one_div_cancel hq.ne'] at this
      have h2 : 1 ≤ q * (T : ℝ) := by rw [hTm]; linarith
      linarith
    have hall : ∀ t : Fin m, frontloadWeights m q t = q := by
      intro t; unfold frontloadWeights; dsimp only; rw [← hT_def]
      exact ite_eq_left_iff.mpr (fun h => absurd (hTm ▸ t.2) h)
    simp_rw [hall, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hTm]; linarith
  · have hT_lt : T < m := lt_of_le_of_ne hT_le_m hTm
    have h1 : ∀ t ∈ univ.filter (fun t : Fin m => t.1 < T), frontloadWeights m q t = q := by
      intro t ht; unfold frontloadWeights; dsimp only; rw [← hT_def]
      exact ite_eq_left_iff.mpr (fun h => absurd (mem_filter.mp ht).2 h)
    have h2 : frontloadWeights m q ⟨T, hT_lt⟩ = 1 - q * (T : ℝ) := by
      unfold frontloadWeights; dsimp only; rw [← hT_def]
      simp
    have h3 : ∀ t ∈ univ.filter (fun t : Fin m => T < t.1), frontloadWeights m q t = 0 := by
      intro t ht; unfold frontloadWeights; dsimp only; rw [← hT_def]
      have hgt := (mem_filter.mp ht).2
      rw [ite_eq_right_iff.mpr (fun h => by omega), ite_eq_right_iff.mpr (fun h => by omega)]
    have huniv : (univ : Finset (Fin m)) =
        univ.filter (fun t : Fin m => t.1 < T) ∪
        ({⟨T, hT_lt⟩} ∪ univ.filter (fun t : Fin m => T < t.1)) := by
      ext t; simp [Fin.ext_iff]; omega
    have hdisj1 : Disjoint ({⟨T, hT_lt⟩} : Finset (Fin m)) (univ.filter (fun t : Fin m => T < t.1)) := by
      rw [disjoint_singleton_left]; simp
    have hdisj2 : Disjoint (univ.filter (fun t : Fin m => t.1 < T))
        ({⟨T, hT_lt⟩} ∪ univ.filter (fun t : Fin m => T < t.1)) := by
      rw [disjoint_union_right]
      exact ⟨by rw [disjoint_singleton_right]; simp,
             disjoint_filter.mpr fun t _ h1' h2' => by omega⟩
    have hsplit : ∑ t : Fin m, frontloadWeights m q t =
        (∑ _t ∈ univ.filter (fun t : Fin m => t.1 < T), q) + (1 - q * (T : ℝ)) := by
      calc ∑ t : Fin m, frontloadWeights m q t
          = ∑ t ∈ univ.filter (fun t : Fin m => t.1 < T) ∪
              ({⟨T, hT_lt⟩} ∪ univ.filter (fun t : Fin m => T < t.1)), frontloadWeights m q t := by
              rw [← huniv]
        _ = (∑ t ∈ univ.filter (fun t : Fin m => t.1 < T), frontloadWeights m q t) +
            (frontloadWeights m q ⟨T, hT_lt⟩ + ∑ t ∈ univ.filter (fun t : Fin m => T < t.1), frontloadWeights m q t) := by
              rw [sum_union hdisj2, sum_union hdisj1, sum_singleton]
        _ = (∑ _t ∈ univ.filter (fun t : Fin m => t.1 < T), q) + (1 - q * (T : ℝ)) := by
              rw [sum_congr rfl h1, h2, sum_eq_zero h3, add_zero]
    rw [hsplit, sum_const, nsmul_eq_mul]
    have hcard : (univ.filter (fun t : Fin m => t.1 < T)).card = T := by
      have : univ.filter (fun t : Fin m => t.1 < T) =
          (Finset.range T).attach.image (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) hT_lt⟩) := by
        ext t; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
        exact ⟨fun ht => ⟨⟨t.1, Finset.mem_range.mpr ht⟩, rfl⟩,
               fun ⟨⟨k, hk⟩, h⟩ => h ▸ Finset.mem_range.mp hk⟩
      rw [this, card_image_of_injective _ (fun a b h => Subtype.ext (Fin.mk.inj h)),
          card_attach, card_range]
    rw [hcard]; ring

/-- **Lemma 2 (Frontloading, Marklund–Infanger–Van Roy 2026).**
For any probability weights `w : Fin m → ℝ` uniformly bounded by `q > 0` and any
antitone sequence `a : Fin m → ℝ`,
`∑ t, w t * a t ≤ ∑ t, frontloadWeights m q t * a t`. -/
theorem lemma2_frontloading {m : ℕ} {q : ℝ} (hq : 0 < q)
    (w a : Fin m → ℝ)
    (hw_nn : ∀ t, 0 ≤ w t) (hw_sum : ∑ t, w t = 1) (hw_le : ∀ t, w t ≤ q)
    (ha_anti : Antitone a) :
    ∑ t : Fin m, w t * a t ≤ ∑ t : Fin m, frontloadWeights m q t * a t := by
  cases m with
  | zero => simp
  | succ n =>
    have hmq : 1 ≤ ((n + 1 : ℕ) : ℝ) * q := by
      calc (1 : ℝ) = ∑ t : Fin (n + 1), w t := hw_sum.symm
        _ ≤ ∑ _t : Fin (n + 1), q := sum_le_sum fun t _ => hw_le t
        _ = ((n + 1 : ℕ) : ℝ) * q := by simp
    set w' := frontloadWeights (n + 1) q
    have hw'_sum : ∑ t : Fin (n + 1), w' t = 1 := frontloadWeights_sum_eq_one hq hmq
    have hdom : ∀ k : ℕ, ∑ t ∈ univ.filter (fun t : Fin (n + 1) => t.1 ≤ k), w t ≤
        ∑ t ∈ univ.filter (fun t : Fin (n + 1) => t.1 ≤ k), w' t := by
      intro k
      set T := Nat.floor (1 / q) with hT_def
      by_cases hk : k < T
      · refine sum_le_sum fun t ht => ?_
        have hlt : t.1 < T := lt_of_le_of_lt (mem_filter.mp ht).2 hk
        have hw't : w' t = q := by
          unfold w' frontloadWeights; dsimp only; rw [← hT_def]
          exact ite_eq_left_iff.mpr (fun h => absurd hlt h)
        rw [hw't]; exact hw_le t
      · have hrest0 : ∑ t ∈ univ.filter (fun t : Fin (n + 1) => k < t.1), w' t = 0 := by
          refine sum_eq_zero fun t ht => ?_
          have hgt : T < t.1 := lt_of_le_of_lt (Nat.le_of_not_lt hk) (mem_filter.mp ht).2
          unfold w' frontloadWeights; dsimp only; rw [← hT_def]
          rw [ite_eq_right_iff.mpr (fun h => by omega), ite_eq_right_iff.mpr (fun h => by omega)]
        have hpart : ∑ t ∈ univ.filter (fun t : Fin (n + 1) => t.1 ≤ k), w' t +
            ∑ t ∈ univ.filter (fun t : Fin (n + 1) => k < t.1), w' t = 1 := by
          rw [← sum_union, ← hw'_sum]
          · congr 1; ext t; simp; omega
          · exact disjoint_filter.mpr fun _ _ h1 h2 => by omega
        have hw_le1 : ∑ t ∈ univ.filter (fun t : Fin (n + 1) => t.1 ≤ k), w t ≤ 1 := by
          rw [← hw_sum]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ => hw_nn t)
        linarith
    have habel : ∀ d : Fin (n + 1) → ℝ, (∑ t, d t = 0) →
        ∑ t : Fin (n + 1), d t * a t =
        ∑ k : Fin n, (∑ t ∈ univ.filter (fun t : Fin (n + 1) => t.1 ≤ k.1), d t) *
          (a k.castSucc - a k.succ) := by
      intro d hd0
      have ha_tel : ∀ t : Fin (n + 1),
          a t = a (Fin.last n) +
            ∑ k ∈ univ.filter (fun k : Fin n => t.1 ≤ k.1), (a k.castSucc - a k.succ) := by
        intro t
        have htel : ∀ r : ℕ, (hr : r ≤ n) →
            a ⟨r, Nat.lt_succ_of_le hr⟩ = a (Fin.last n) +
              ∑ k ∈ univ.filter (fun k : Fin n => r ≤ k.1), (a k.castSucc - a k.succ) := by
          intro r hr
          induction hdiff : n - r generalizing r with
          | zero =>
            have hrn : r = n := by omega
            subst r
            have hempty : univ.filter (fun k : Fin n => n ≤ k.1) = ∅ := by
              ext k; simp
            rw [hempty, sum_empty, add_zero]; rfl
          | succ d' ih =>
            have hr_lt : r < n := by omega
            have hstep := ih (r + 1) (by omega) (by omega)
            have hsplit : univ.filter (fun k : Fin n => r ≤ k.1) =
                insert ⟨r, hr_lt⟩ (univ.filter (fun k : Fin n => r + 1 ≤ k.1)) := by
              ext k; simp [Fin.ext_iff]; omega
            rw [hsplit, sum_insert (by simp)]
            change a ⟨r, Nat.lt_succ_of_le hr⟩ = a (Fin.last n) +
              ((a ⟨r, Nat.lt_succ_of_le hr⟩ - a ⟨r + 1, Nat.lt_succ_of_le (by omega)⟩) +
                ∑ k ∈ univ.filter (fun k : Fin n => r + 1 ≤ k.1), (a k.castSucc - a k.succ))
            linarith
        exact htel t.1 (Nat.lt_succ_iff.mp t.2)
      calc
        ∑ t : Fin (n + 1), d t * a t
          = ∑ t : Fin (n + 1), (d t * a (Fin.last n) +
              ∑ k ∈ univ.filter (fun k : Fin n => t.1 ≤ k.1), d t * (a k.castSucc - a k.succ)) := by
              refine sum_congr rfl fun t _ => ?_
              rw [ha_tel t, mul_add, mul_sum]
        _ = (∑ t : Fin (n + 1), d t) * a (Fin.last n) +
              ∑ t : Fin (n + 1), ∑ k ∈ univ.filter (fun k : Fin n => t.1 ≤ k.1),
                d t * (a k.castSucc - a k.succ) := by
              rw [sum_add_distrib, ← sum_mul]
        _ = ∑ k : Fin n, ∑ t ∈ univ.filter (fun t : Fin (n + 1) => t.1 ≤ k.1),
              d t * (a k.castSucc - a k.succ) := by
              rw [hd0, zero_mul, zero_add]
              simp_rw [sum_filter]
              exact sum_comm
        _ = ∑ k : Fin n, (∑ t ∈ univ.filter (fun t : Fin (n + 1) => t.1 ≤ k.1), d t) *
              (a k.castSucc - a k.succ) := by
              refine sum_congr rfl fun k _ => (sum_mul _ _ _).symm
    have hdiff_sum : ∑ t : Fin (n + 1), (w' t - w t) = 0 := by
      rw [sum_sub_distrib, hw'_sum, hw_sum, sub_self]
    have hsub := habel (fun t => w' t - w t) hdiff_sum
    have hnn : 0 ≤ ∑ t : Fin (n + 1), (w' t - w t) * a t := by
      rw [hsub]
      refine sum_nonneg fun k _ => mul_nonneg ?_ ?_
      · rw [sum_sub_distrib]; linarith [hdom k.1]
      · exact sub_nonneg.mpr (ha_anti (Fin.castSucc_le_succ k))
    simp_rw [sub_mul, sum_sub_distrib] at hnn
    linarith

/-- **Lemma 3 (Positive-part mean-variance bound, Marklund–Infanger–Van Roy 2026).**
For any real random variable `X` on `(Ω, P)` with mean `μ = E[X]` and variance `σ² = Var(X)`,
`E[max(X, 0)] ≤ (μ + √(μ² + σ²)) / 2`. -/
theorem lemma3_posPart_le_mean_variance {Ω : Type*} [Fintype Ω]
    (P : FinProb Ω) (X : Ω → ℝ) :
    P.expect (fun ω => max (X ω) 0) ≤
      (P.expect X + Real.sqrt ((P.expect X) ^ 2 + P.variance X)) / 2 := by
  have hmax : ∀ ω, max (X ω) 0 = (X ω + |X ω|) / 2 := fun ω => by
    rcases le_total (X ω) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  have hexp : P.expect (fun ω => max (X ω) 0) =
      (P.expect X + P.expect (fun ω => |X ω|)) / 2 := by
    have : (fun ω => max (X ω) 0) = fun ω => (1 / 2 : ℝ) * (X ω + |X ω|) := by
      funext ω; rw [hmax ω]; ring
    rw [this, P.expect_smul, P.expect_add]; ring
  rw [hexp]
  have hcs : P.expect (fun ω => |X ω|) ≤ Real.sqrt (P.expect (fun ω => (X ω) ^ 2)) := by
    have h1 := P.expect_abs_sq_le_expect_sq X
    exact Real.le_sqrt_of_sq_le h1
  rw [P.expect_sq_eq_mean_sq_add_variance X] at hcs
  linarith

/-- **Lemma 4 (Linear positive-part bound, Marklund–Infanger–Van Roy 2026).**
When `0 ≤ E[X]`, `E[max(X, 0)] ≤ E[X] + √Var(X) / 2`. -/
theorem lemma4_posPart_le_mean_add_half_std {Ω : Type*} [Fintype Ω]
    (P : FinProb Ω) (X : Ω → ℝ) (hμ : 0 ≤ P.expect X) :
    P.expect (fun ω => max (X ω) 0) ≤
      P.expect X + Real.sqrt (P.variance X) / 2 := by
  have h3 := lemma3_posPart_le_mean_variance P X
  set μ := P.expect X
  set σ := Real.sqrt (P.variance X)
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ_sq : σ ^ 2 = P.variance X := Real.sq_sqrt (P.variance_nonneg X)
  have hsqrt : Real.sqrt (μ ^ 2 + P.variance X) ≤ μ + σ := by
    rw [← hσ_sq]
    have hsq : μ ^ 2 + σ ^ 2 ≤ (μ + σ) ^ 2 := by nlinarith
    calc Real.sqrt (μ ^ 2 + σ ^ 2)
        ≤ Real.sqrt ((μ + σ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = μ + σ := Real.sqrt_sq (by linarith)
  linarith

/-- **Theorem 6 (Fixed-length communication lower bound, Marklund–Infanger–Van Roy 2026).**
If `r* ⊥ r̂ | M` and `M` is a `k`-bit message (`M : Ω → Fin (2 ^ k)`), then
`I(r*; r̂) ≤ k * log 2` (i.e. `I_2(r*; r̂) ≤ k` bits). -/
theorem theorem6_fixed_length_communication {Ω α β : Type*}
    [Fintype Ω] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {k : ℕ} (P : FinProb Ω) (rStar : Ω → α) (rHat : Ω → β) (M : Ω → Fin (2 ^ k))
    (hmarkov : IsCondIndep P rStar rHat M) :
    mutualInfo P rStar rHat ≤ (k : ℝ) * Real.log 2 := by
  have h1 : mutualInfo P rStar rHat ≤ mutualInfo P rStar M :=
    mutualInfo_data_processing_markov P rStar rHat M hmarkov
  have h2 : mutualInfo P rStar M = mutualInfo P M rStar := mutualInfo_symm P rStar M
  have h3 : mutualInfo P M rStar ≤ shannonEntropy (P.map M) :=
    mutualInfo_le_entropy_left P M rStar
  have : Nonempty (Fin (2 ^ k)) := ⟨⟨0, by positivity⟩⟩
  have h4 : shannonEntropy (P.map M) ≤ Real.log (Fintype.card (Fin (2 ^ k))) :=
    shannonEntropy_le_log_card (P.map M)
  have h5 : Real.log (Fintype.card (Fin (2 ^ k))) = (k : ℝ) * Real.log 2 := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  linarith

end ConsequentialistCatastrophe
