import ConsequentialistCatastrophe.Extensions

/-!
# ConsequentialistCatastrophe.Witnesses

Concrete finite witnesses and counterexamples:
1. `witness_lemma4_fails_negative_mean`: Explicit 2-point distribution on `Bool` with
   `μ = -1/2 < 0`, `V̄_+ = 1/4`, where Lemma 4's bound `μ + σ/2 < 0 < 1/4 = V̄_+` fails,
   while Extension 1A's `exactPosUpper μ σ = 1/4 = V̄_+` is exact.
2. `witness_lemma3_tight`: The same distribution attains exact equality in Lemma 3.
3. `witness_lemma2_tight`: Explicit `m = 3`, `q = 2/5` distribution attaining equality in Lemma 2.
4. `witness_goodhart_catastrophe_and_goldilocks_recovery`: Explicit 3-outcome, 3-policy
   deterministic environment where an unregularized misspecified proxy suffers Goodhart
   catastrophe (`V̂ = -1 < 0 = V₀`), while KL-regularized optimization of the binary-erasure
   proxy at `λ = 1` achieves `V̂_{P₀, 1} > V₀` under any mutual-information budget `K > 0`.
-/

open scoped BigOperators
open Finset

namespace ConsequentialistCatastrophe

/-! ## 1. Negative-Mean Counterexample to Lemma 4 & Exact Tightness of Lemma 3 -/

/-- 2-point distribution with `P(true) = 1/4` and `P(false) = 3/4`. -/
noncomputable def negMeanProb : FinProb Bool where
  p b := if b then 1 / 4 else 3 / 4
  nonneg b := by cases b <;> norm_num
  sum_eq_one := by simp; norm_num

/-- Signed reward `X(true) = 1`, `X(false) = -1`. -/
def negMeanRV : Bool → ℝ := fun b => if b then 1 else -1

theorem negMean_expect : negMeanProb.expect negMeanRV = -1 / 2 := by
  unfold FinProb.expect negMeanProb negMeanRV
  simp [Fintype.sum_bool]; norm_num

theorem negMean_variance : negMeanProb.variance negMeanRV = 3 / 4 := by
  unfold FinProb.variance
  rw [negMean_expect]
  unfold FinProb.expect negMeanProb negMeanRV
  simp [Fintype.sum_bool]; norm_num

theorem negMean_posPart : negMeanProb.expect (fun b => max (negMeanRV b) 0) = 1 / 4 := by
  unfold FinProb.expect negMeanProb negMeanRV
  simp [Fintype.sum_bool]

/-- **Counterexample to Lemma 4 when `μ < 0`:**
`μ + σ / 2 < 0 < 1/4 = E[max(X, 0)]`, showing that `0 ≤ μ` is genuinely necessary in
Lemma 4 and Theorem 1, and that `Bern(μ + σ / 2)` can fail to be a valid distribution. -/
theorem witness_lemma4_fails_negative_mean :
    negMeanProb.expect negMeanRV + Real.sqrt (negMeanProb.variance negMeanRV) / 2 < 0 ∧
    0 < negMeanProb.expect (fun b => max (negMeanRV b) 0) := by
  rw [negMean_expect, negMean_variance, negMean_posPart]
  constructor
  · have hsqrt : Real.sqrt (3 / 4 : ℝ) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · norm_num

/-- **Exact tightness of Lemma 3 (and Extension 1A) on the same distribution:**
`E[max(X, 0)] = (μ + √(μ² + σ²)) / 2 = 1/4`. -/
theorem witness_lemma3_tight :
    negMeanProb.expect (fun b => max (negMeanRV b) 0) =
      exactPosUpper (negMeanProb.expect negMeanRV) (Real.sqrt (negMeanProb.variance negMeanRV)) := by
  rw [negMean_expect, negMean_variance, negMean_posPart]
  unfold exactPosUpper
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  norm_num

/-! ## 2. Exact Tightness Witness for Lemma 2 (Frontloading) -/

/-- Exact tightness of Lemma 2 at `m = 3`, `q = 2/5`, `w = (2/5, 2/5, 1/5)`, `a = (3, 2, 1)`. -/
theorem witness_lemma2_tight :
    let w : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]
    let a : Fin 3 → ℝ := ![3, 2, 1]
    ∑ t : Fin 3, w t * a t = ∑ t : Fin 3, frontloadWeights 3 (2 / 5) t * a t ∧
    ∑ t : Fin 3, w t * a t = 11 / 5 := by
  intro w a
  have hfl : Nat.floor (1 / (2 / 5 : ℝ)) = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hw0 : frontloadWeights 3 (2 / 5) 0 = 2 / 5 := by
    unfold frontloadWeights; rw [hfl]; simp
  have hw1 : frontloadWeights 3 (2 / 5) 1 = 2 / 5 := by
    unfold frontloadWeights; rw [hfl]; simp
  have hw2 : frontloadWeights 3 (2 / 5) 2 = 1 / 5 := by
    unfold frontloadWeights; rw [hfl]; simp; norm_num
  constructor
  · simp only [Fin.sum_univ_three, hw0, hw1, hw2, w, a, Matrix.cons_val_zero,
               Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
    norm_num
  · simp only [Fin.sum_univ_three, w, a, Matrix.cons_val_zero,
               Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
    norm_num

/-! ## 3. Simultaneous Goodhart Catastrophe & Goldilocks Recovery Witness -/

/-- Point-mass distribution on `o₀ : Fin 3`. -/
def dirac3 (o₀ : Fin 3) : FinProb (Fin 3) where
  p o := if o = o₀ then 1 else 0
  nonneg o := by split_ifs <;> norm_num
  sum_eq_one := by simp

/-- Uniform baseline policy distribution `P₀` on `Fin 3`. -/
noncomputable def unif3 : FinProb (Fin 3) where
  p _ := 1 / 3
  nonneg _ := by norm_num
  sum_eq_one := by rw [Fin.sum_univ_three]; norm_num

/-- Deterministic 3-outcome, 3-policy environment where policy `i` deterministically produces outcome `i`. -/
def detEnv3 : Unit → Fin 3 → FinProb (Fin 3) := fun _ π => dirac3 π

/-- Point-mass probability space on `Unit`. -/
def unitProb : FinProb Unit where
  p _ := 1
  nonneg _ := by norm_num
  sum_eq_one := by simp

/-- True reward `r* = (1, 0, -1)` on `Fin 3`. -/
def witnessRStar : Unit → Fin 3 → Fin 3 := fun _ o => o
def witnessVal : Fin 3 → ℝ := ![1, 0, -1]

/-- Misspecified proxy `r̂ = (0, 1, 2)` that ranks the catastrophic outcome `2` highest. -/
def witnessMisspecProxy : Fin 3 → ℝ := ![0, 1, 2]

/-- **Simultaneous Goodhart Catastrophe and Goldilocks Recovery Witness:**
1. Baseline contemporary value is `V₀ = 0`.
2. Unregularized optimization of the misspecified proxy `r̂ = (0, 1, 2)` selects policy `2`
   and achieves catastrophic value `V̂ = -1 < 0 = V₀`.
3. Under **any** information budget `K > 0`, KL-regularized optimization (`λ = 1`) of the
   binary-erasure proxy `r̂_ε` achieves `I(r*; r̂_ε) ≤ K` and strictly positive value gain
   `V̂_{P₀, 1} - V₀ ≥ ε / 12 > 0`. -/
theorem witness_goodhart_catastrophe_and_goldilocks_recovery (K : ℝ) (hK : 0 < K) :
    -- (1) Baseline V₀ = 0
    unif3.expect (policyReward detEnv3 (fun ω o => witnessVal (witnessRStar ω o)) ()) = 0 ∧
    -- (2) Unregularized misspecified proxy picks policy 2 with true value -1 < V₀
    (∀ π : Fin 3, ∑ o, (detEnv3 () π).p o * witnessMisspecProxy o ≤
        ∑ o, (detEnv3 () 2).p o * witnessMisspecProxy o) ∧
    (∑ o, (detEnv3 () 2).p o * witnessVal (witnessRStar () o) = -1) ∧
    -- (3) KL-regularized Goldilocks recovery at λ = 1 with I ≤ K and explicit gain ≥ ε / 12 > 0
    (let ε := min 1 (K / (shannonEntropy (unitProb.map witnessRStar) + 1))
     ∃ (hε0 : 0 < ε) (hε1 : ε ≤ 1),
       mutualInfo (FinProb.prod unitProb (bernBool ε hε0.le hε1))
         (witnessRStar ∘ Prod.fst) (erasureProxy witnessRStar) ≤ K ∧
       ε / 12 ≤
         regValue (FinProb.prod unitProb (bernBool ε hε0.le hε1))
           (fun ωb => detEnv3 ωb.1) (fun ωb o => witnessVal (witnessRStar ωb.1 o))
           (erasureProxyVal witnessRStar witnessVal) unif3 1 -
         regValue (FinProb.prod unitProb (bernBool ε hε0.le hε1))
           (fun ωb => detEnv3 ωb.1) (fun ωb o => witnessVal (witnessRStar ωb.1 o))
           (erasureProxyVal witnessRStar witnessVal) unif3 0) := by
  have hpol : ∀ π : Fin 3,
      policyReward detEnv3 (fun ω o => witnessVal (witnessRStar ω o)) () π = witnessVal π := by
    intro π
    unfold policyReward detEnv3 dirac3 witnessRStar
    simp
  have hV0 : unif3.expect (policyReward detEnv3 (fun ω o => witnessVal (witnessRStar ω o)) ()) = 0 := by
    unfold FinProb.expect
    simp_rw [hpol]
    unfold unif3 witnessVal
    norm_num [Fin.sum_univ_three]
  have hvar : unif3.variance (policyReward detEnv3 (fun ω o => witnessVal (witnessRStar ω o)) ()) = 2 / 3 := by
    unfold FinProb.variance
    rw [hV0]
    unfold FinProb.expect
    simp_rw [hpol]
    unfold unif3 witnessVal
    norm_num [Fin.sum_univ_three]
  refine ⟨hV0, ?_, ?_, ?_⟩
  · intro π
    unfold detEnv3 dirac3 witnessMisspecProxy
    fin_cases π <;> norm_num [Fin.sum_univ_three]
  · unfold detEnv3 dirac3 witnessVal witnessRStar
    norm_num [Fin.sum_univ_three]
  · have hval_ge : ∀ v : Fin 3, -1 ≤ witnessVal v := fun v => by
      fin_cases v <;> simp [witnessVal] <;> norm_num
    have hval_le : ∀ v : Fin 3, witnessVal v ≤ 1 := fun v => by
      fin_cases v <;> simp [witnessVal] <;> norm_num
    obtain ⟨hε0, hε1, hMI, hgain⟩ := extension2_quantitative_goldilocks_at_one
      unitProb detEnv3 witnessRStar witnessVal unif3 hval_ge hval_le K hK
    refine ⟨hε0, hε1, hMI, ?_⟩
    have hexp_var : unitProb.expect
        (fun ω => unif3.variance (policyReward detEnv3 (fun ω' o => witnessVal (witnessRStar ω' o)) ω)) = 2 / 3 := by
      unfold FinProb.expect unitProb
      simp [hvar]
    rw [hexp_var] at hgain
    linarith

end ConsequentialistCatastrophe
