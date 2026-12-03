import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

-- Credit: @fenjiangmiantiao
/-! A finite interval certificate and an explicit Chebyshev estimate suffice.
The Euler-weight estimate is proved below by inserting one prime at a time. -/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1

open Finset

/-- Finite certificate for the relaxed odd square-free weight. -/
def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → n ≤ 3594641 → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    let t : ℝ := ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p:ℝ)
    let B : ℝ := ∑ d ∈ ((Icc 2 D).filter Odd).filter Squarefree, Real.log (d:ℝ) / d.totient
    ∃ S a b w : ℝ, 0 < S ∧ a ≤ S*t ∧ S*t ≤ b ∧ S*B ≤ w ∧ 0 ≤ w ∧
      24 * max (S*n-a) (b-S*n) * w ≤ n*S^2

/-- Integer form of Dusart, arXiv:1002.0442, Theorem 5.2, k=2. -/
def H2 : Prop :=
  ∀ n : ℕ, 3594641 < n →
    |(∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p:ℝ)) - (n:ℝ)| ≤ n / (5 * (Real.log n)^2)

section Assembly
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H2 := by
  classical
  intro hFinite hDusart
  let cutoff (n : Nat) : Nat := (n / n.sqrt.sqrt).sqrt

  have sqrt_upper (n : Nat) : n + 1 ≤ (n.sqrt + 1)^2 := by
    apply Nat.succ_le_of_lt
    simpa [Nat.pow_succ] using Nat.lt_succ_sqrt n

  have cutoff_sq_mul (n : Nat) : cutoff n ^ 2 * n.sqrt.sqrt ≤ n := by
    have h : cutoff n ^ 2 ≤ n / n.sqrt.sqrt := by
      simpa [cutoff, Nat.pow_succ] using (Nat.sqrt_le (n / n.sqrt.sqrt))
    exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.div_mul_le_self ..)

  have fourth_root_upper (n : Nat) : n + 1 ≤ (n.sqrt.sqrt + 1)^4 := by
    calc
      n + 1 ≤ (n.sqrt + 1)^2 := sqrt_upper n
      _ ≤ ((n.sqrt.sqrt + 1)^2)^2 := Nat.pow_le_pow_left (sqrt_upper n.sqrt) 2
      _ = _ := by simp [← Nat.pow_mul]

  -- Desquare the real-power estimate by proving its integer equivalent directly.
  have cutoff_pow_five_le (n : Nat) (hn : 65536 ≤ n) : cutoff n ^ 5 ≤ n^2 := by
    let k := n.sqrt.sqrt
    have hfour : n + 1 ≤ (k+1)^4 := fourth_root_upper n
    have hk : 16 ≤ k := by
      apply Classical.byContradiction
      intro h
      have hsmall := Nat.pow_le_pow_left (show k+1 ≤ 16 by omega) 4
      omega
    have hn5 : n ≤ k^5 := calc
      n ≤ (k+1)^4 := by omega
      _ ≤ (2*k)^4 := Nat.pow_le_pow_left (by omega) 4
      _ = 16*k^4 := by rw [Nat.mul_pow]
      _ ≤ k*k^4 := Nat.mul_le_mul_right _ hk
      _ = k^5 := by rw [Nat.pow_succ k 4, Nat.mul_comm]
    let d := cutoff n
    have hprod : d^2*k ≤ n := cutoff_sq_mul n
    have hd : d ≤ k^2 := by
      apply Classical.byContradiction
      intro h
      have h1 : k^2 < d := by omega
      have h2 : (k^2)^2 < d^2 := Nat.pow_lt_pow_left h1 (by decide)
      have h3 := Nat.mul_lt_mul_of_pos_right h2 (show 0 < k by omega)
      have eq : (k^2)^2*k = k^5 := by simp [Nat.pow_succ, Nat.mul_assoc]
      omega
    calc
      cutoff n ^ 5 = (d^2)^2*d := by simp [d, Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (d^2)^2*k^2 := Nat.mul_le_mul_left _ hd
      _ = (d^2*k)^2 := (Nat.mul_pow ..).symm
      _ ≤ n^2 := Nat.pow_le_pow_left hprod 2

  let theta (n : ℕ) : ℝ :=
    ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p

  let summand (d : ℕ) : ℝ :=
    |(ArithmeticFunction.moebius d : ℝ)| * Real.log d / (Nat.totient d : ℝ)

  let weight (n D : ℕ) : ℝ :=
    ∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n), summand d

  let oddWeight (D : ℕ) : ℝ :=
    ∑ d ∈ (Icc 2 D).filter Odd, summand d

  -- Identify the majorant with the exact set of terms used to build the Python weight table.
  have oddWeight_eq_squarefree (D : ℕ) :
      oddWeight D = ∑ d ∈ ((Icc 2 D).filter Odd).filter Squarefree,
        Real.log d / (Nat.totient d : ℝ) := by
    classical
    unfold oddWeight
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl
    intro d _
    unfold summand
    rw [← Int.cast_abs, ArithmeticFunction.abs_moebius]
    split_ifs <;> simp

  have weight_le_oddWeight {n : ℕ} (hn : Even n) (D : ℕ) :
      weight n D ≤ oddWeight D := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨hI, hc⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨hI, Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right hn.two_dvd hc)⟩
    · intro d hd _
      have hdpos : (1 : ℝ) ≤ d := by exact_mod_cast
        (show 1 ≤ d from (by have := (mem_Icc.mp (mem_filter.mp hd).1).1; omega))
      exact div_nonneg (mul_nonneg (abs_nonneg _) (Real.log_nonneg hdpos)) (by positivity)

  have log_cutoff_le {n : ℕ} (hn : 65536 ≤ n) :
      Real.log (cutoff n) ≤ (2/5) * Real.log n := by
    by_cases h : cutoff n = 0
    · rw [h]; simp only [Nat.cast_zero, Real.log_zero]
      have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      linarith
    · have hp : (0:ℝ) < cutoff n := by exact_mod_cast Nat.pos_of_ne_zero h
      have hcast : ((cutoff n : ℝ)^5) ≤ (n:ℝ)^2 := by exact_mod_cast cutoff_pow_five_le n hn
      have hl := Real.log_le_log (pow_pos hp 5) hcast
      rw [Real.log_pow, Real.log_pow] at hl
      push_cast at hl
      linarith

  -- A scaled pair of endpoints and an upper weight certify the original real inequality.
  have finite_of_scaled_bounds {n D : ℕ} (hn : Even n) {S a b B : ℝ}
      (hs : 0 < S) (ha : a ≤ S * theta n) (hb : S * theta n ≤ b)
      (hw : S * oddWeight D ≤ B) (hB : 0 ≤ B)
      (hcheck : 24 * max (S*n - a) (b - S*n) * B ≤ n * S^2) :
      |theta n - n| * weight n D ≤ n / 24 := by
    let E := max (S*n - a) (b - S*n)
    have he : S * |theta n - n| ≤ E := by
      have hrewrite : S * |theta n - n| = |S*(theta n - n)| := by rw [abs_mul, abs_of_pos hs]
      rw [hrewrite]
      apply abs_le.mpr
      constructor
      · have := le_max_left (S*n - a) (b - S*n)
        dsimp [E]; linarith
      · have := le_max_right (S*n - a) (b - S*n)
        dsimp [E]; linarith
    have hw' := (mul_le_mul_of_nonneg_left (weight_le_oddWeight hn D) hs.le).trans hw
    have h := (mul_le_mul_of_nonneg_left hw' (mul_nonneg hs.le (abs_nonneg _))).trans
      (mul_le_mul_of_nonneg_right he hB)
    have hscaled : S^2 * (24 * (|theta n - n| * weight n D)) ≤ S^2 * n := by
      change 24 * E * B ≤ _ at hcheck
      nlinarith only [hcheck, h]
    have := le_of_mul_le_mul_left hscaled (sq_pos_of_pos hs)
    linarith

  let oddFactor (x : ℝ) := 1 + 1 / (2*x*(2*x+1))
  let envelope (x : ℝ) := 1 + 1/(2*x)

  have factor_step {x : ℝ} (hx : 1 ≤ x) :
      oddFactor x * envelope (x+1) ≤ envelope x := by
    unfold oddFactor envelope
    have hx0 : 0 < x := by linarith
    field_simp
    nlinarith

  -- Uniform majorant for the Euler product, even when every odd composite is included.
  have odd_factor_product_le (k : ℕ) :
      (∏ i ∈ range k, (1 + 1 / (2*((i:ℝ)+1)*(2*((i:ℝ)+1)+1)))) ≤ 3/2 := by
    have strong (j : ℕ) :
        (∏ i ∈ range j, oddFactor ((i:ℝ)+1)) * envelope ((j:ℝ)+1) ≤ 3/2 := by
      induction j with
      | zero => norm_num [envelope]
      | succ j ih =>
        rw [prod_range_succ, Nat.cast_succ, mul_assoc]
        refine le_trans (mul_le_mul_of_nonneg_left (factor_step (x := (j:ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) j])) ?_) ih
        apply prod_nonneg
        intro i _
        unfold oddFactor
        positivity
    have h := strong k
    have he : 1 ≤ envelope ((k:ℝ)+1) := by unfold envelope; linarith [show (0:ℝ) ≤ 1 / (2*((k:ℝ)+1)) by positivity]
    have hp : 0 ≤ ∏ i ∈ range k, oddFactor ((i:ℝ)+1) := by
      apply prod_nonneg; intro i _; unfold oddFactor; positivity
    exact (le_mul_of_one_le_right hp he).trans h

  -- Close the large branch once Dusart and the divisor-sum estimate are available.
  have large_of_estimates {n D : ℕ} (hL : 12 ≤ Real.log n)
      (hD0 : 0 ≤ Real.log D) (hD : Real.log D ≤ (2/5) * Real.log n)
      (hW : weight n D ≤ (3/2) * Real.log D * (1 + Real.log D / 2))
      (hTheta : |theta n - n| ≤ n / (5 * (Real.log n)^2)) :
      |theta n - n| * weight n D ≤ n / 24 := by
    let L := Real.log n
    let T := Real.log D
    change 12 ≤ L at hL
    change T ≤ 2/5*L at hD
    change 0 ≤ T at hD0
    have h5 : 0 < 5*L^2 := by positivity
    have hb := (le_div_iff₀ h5).mp hTheta
    have hprod := mul_le_mul hD (show 1+T/2 ≤ 1+(2/5*L)/2 by linarith)
      (show 0 ≤ 1+T/2 by linarith) (show 0 ≤ 2/5*L by linarith)
    have hw : 24*weight n D ≤ 5*L^2 := by
      change weight n D ≤ 3/2*T*(1+T/2) at hW
      nlinarith only [hprod, hW, mul_nonneg (show 0 ≤ L by linarith) (show 0 ≤ L-12 by linarith)]
    have := mul_le_mul_of_nonneg_left hw (abs_nonneg (theta n - n))
    linarith

  -- Assemble both ranges at the platform's exact integer cutoff. All outstanding number-theoretic and finite-certificate inputs are explicit hypotheses.
  have theta_step_of_bounds
      (hFinite : ∀ n : ℕ, 50000 < n → n ≤ 3594641 → Even n →
        ∃ S a b B : ℝ, 0 < S ∧ a ≤ S * theta n ∧ S * theta n ≤ b ∧
          S * oddWeight (cutoff n) ≤ B ∧ 0 ≤ B ∧
          24 * max (S*n-a) (b-S*n) * B ≤ n*S^2)
      (hWeight : ∀ n : ℕ, 3594641 < n → Even n →
        weight n (cutoff n) ≤ 3/2 * Real.log (cutoff n) * (1 + Real.log (cutoff n)/2))
      (hDusart : ∀ n : ℕ, 3594641 < n → |theta n - n| ≤ n / (5*(Real.log n)^2)) :
      ∀ n : ℕ, 50000 < n → Even n →
        let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
        let θ : ℝ := ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)
        |θ - (n : ℝ)| * (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n),
          |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) / (Nat.totient d : ℝ)) ≤ (n : ℝ) / 24 := by
    intro n hn he
    change |theta n - n| * weight n (cutoff n) ≤ n / 24
    by_cases hs : n ≤ 3594641
    · obtain ⟨_, _, _, _, hS, ha, hb, hw, hB, hc⟩ := hFinite n hn hs he
      exact finite_of_scaled_bounds he hS ha hb hw hB hc
    · have hn' : 3594641 < n := by omega
      have h2 := Real.le_log_one_add_of_nonneg (x := (1:ℝ)) (by norm_num)
      norm_num at h2
      have hpow : (2:ℝ)^18 ≤ n := by exact_mod_cast (show 2^18 ≤ n by omega)
      have hlog := Real.log_le_log (by norm_num : 0 < (2:ℝ)^18) hpow
      rw [Real.log_pow] at hlog
      have hL : 12 ≤ Real.log n := by push_cast at hlog; linarith
      exact large_of_estimates (hL := hL) (Real.log_natCast_nonneg _)
        (log_cutoff_le (by omega)) (hWeight n hn' he) (hDusart n hn')

  let odds (D : ℕ) := (Icc 1 D).filter Odd
  let factor (p d : ℕ) : ℝ :=
    if p ∣ d then 1 + 1 / ((p : ℝ) - 1) else 1
  let mass (P : Finset ℕ) (d : ℕ) : ℝ :=
    (∏ p ∈ P, factor p d) / d
  let increase (p : ℕ) : ℝ := 1 + 1 / ((p:ℝ) * (p-1:ℝ))

  have sum_division (s : Finset ℕ) (f : ℕ → ℝ) (b : ℝ) :
      (∑ i ∈ s, f i) / b = ∑ i ∈ s, f i / b := by simp only [div_eq_mul_inv, sum_mul]

  have mass_nonneg {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (d : ℕ) :
      0 ≤ mass P d := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply prod_nonneg
    intro p h
    have : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
    unfold factor
    split <;> positivity

  have mass_mul {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
      {p : ℕ} (hp : p.Prime) (hnot : p ∉ P) (d : ℕ) :
      mass P (p*d) = mass P d / p := by
    have he : ∀ q ∈ P, factor q (p*d) = factor q d := by
      intro q hq
      have hqp : ¬ q ∣ p := by
        intro h
        have := (hp.eq_one_or_self_of_dvd q h).resolve_left (hP q hq).ne_one
        exact hnot (this ▸ hq)
      simp [factor, (hP q hq).dvd_mul, hqp]
    unfold mass
    rw [prod_congr rfl he, Nat.cast_mul, div_div, mul_comm (p:ℝ)]

  have multiples_le {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
      {p : ℕ} (hp : p.Prime) (hn : p ∉ P) (D : ℕ) :
      (∑ d ∈ (odds D).filter (p ∣ ·), mass P d) ≤ (∑ d ∈ odds D, mass P d) / p := by
    classical
    let M := (odds D).filter (p ∣ ·)
    have recov {d : ℕ} (hd : d ∈ M) : p*(d/p) = d :=
      Nat.mul_div_cancel' (mem_filter.mp hd).2
    have hs : M.image (·/p) ⊆ odds D := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := mem_image.mp he
      obtain ⟨hi,ho⟩ := mem_filter.mp (mem_filter.mp hd).1
      have hodd : Odd (p*(d/p)) := (recov hd).symm ▸ ho
      have hpos : 1 ≤ d/p := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hi).1 (mem_filter.mp hd).2) hp.pos
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,(Nat.div_le_self ..).trans (mem_Icc.mp hi).2⟩,
        (Nat.odd_mul.mp hodd).2⟩
    have hinj : Set.InjOn (·/p) (M : Set ℕ) := by
      intro a ha b hb hab
      exact (recov ha).symm.trans ((congrArg (p*·) hab).trans (recov hb))
    calc
      _ = ∑ d ∈ M, mass P (d/p) / p := by
        apply sum_congr rfl
        intro d hd
        exact (congrArg (mass P) (recov hd)).symm.trans (mass_mul hP hp hn _)
      _ = (∑ d ∈ M.image (·/p), mass P d) / p := by rw [sum_image hinj, sum_division]
      _ ≤ _ := div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => mass_nonneg hP d)) (Nat.cast_nonneg _)

  have sieve_bound (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (D : ℕ) :
      (∑ d ∈ odds D, mass P d) ≤ (∑ d ∈ odds D, (1:ℝ)/d) * ∏ p ∈ P, increase p := by
    classical
    induction P using Finset.induction_on with
    | empty => simp [mass]
    | @insert p P hnot ih =>
      have hp := hP p (mem_insert_self ..)
      have hsub : ∀ q ∈ P, Nat.Prime q := fun q h => hP q (mem_insert_of_mem h)
      have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
      have hsplit (d : ℕ) : mass (insert p P) d =
          mass P d + (if p ∣ d then mass P d else 0) / ((p:ℝ)-1) := by
        unfold mass
        rw [prod_insert hnot]
        by_cases h : p ∣ d
        · simp [factor,h]; ring
        · simp [factor,h]
      rw [prod_insert hnot]
      simp_rw [hsplit]
      rw [sum_add_distrib, ← sum_division, ← sum_filter]
      calc
        _ ≤ (∑ d ∈ odds D, mass P d) + ((∑ d ∈ odds D, mass P d) / p)/((p:ℝ)-1) :=
          add_le_add le_rfl (div_le_div_of_nonneg_right (multiples_le hsub hp hnot D)
            (show 0 ≤ (p:ℝ)-1 by linarith))
        _ = (∑ d ∈ odds D, mass P d) * increase p := by unfold increase; rw [div_div]; ring
        _ ≤ _ := by
          rw [mul_comm (increase p), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (ih hsub) (by unfold increase; positivity)

  have odd_harmonic (D : ℕ) :
      (∑ d ∈ odds D, (1:ℝ)/d) ≤ 1 + Real.log D / 2 := by
    have atOdd (k : ℕ) : (∑ d ∈ odds (2*k+1), (1:ℝ)/d) ≤ 1 + Real.log (2*k+1:ℕ)/2 := by
      induction k with
      | zero => norm_num [odds, Nat.odd_iff, filter_singleton]
      | succ k ih =>
        let b := 2*k+1
        let a := 2*(k+1)+1
        have hset : odds a = insert a (odds b) := by
          ext d
          simp only [odds, mem_filter, mem_Icc, mem_insert, Nat.odd_iff]
          dsimp [a,b]; omega
        have hnot : a ∉ odds b := by simp [odds,a,b]
        have hbp : (0:ℝ) < b := by dsimp [b]; positivity
        have hap : (0:ℝ) < a := by dsimp [a]; positivity
        have hab : (a:ℝ) = b+2 := by dsimp [a,b]; push_cast; ring
        have he := Real.one_sub_inv_le_log_of_pos (div_pos hap hbp)
        rw [Real.log_div hap.ne' hbp.ne', inv_div] at he
        have hr : 1 - (b:ℝ)/a = 2/a := by field_simp; linarith
        rw [hr] at he
        change (∑ d ∈ odds a, (1:ℝ)/d) ≤ 1 + Real.log a/2
        change (∑ d ∈ odds b, (1:ℝ)/d) ≤ 1 + Real.log b/2 at ih
        have twice : (2:ℝ)/a = 2*(1/(a:ℝ)) := by ring
        rw [twice] at he
        rw [hset, sum_insert hnot]; linarith
    by_cases hD : D=0
    · simp [hD,odds]
    let k := (D-1)/2
    have hk : 2*k+1 ≤ D := by dsimp [k]; omega
    have he : odds D = odds (2*k+1) := by
      ext d
      simp only [odds, mem_filter, mem_Icc, Nat.odd_iff]
      dsimp [k]; omega
    have hlog := Real.log_le_log (by positivity : (0:ℝ) < (2*k+1:ℕ))
      (show ((2*k+1:ℕ):ℝ) ≤ D by exact_mod_cast hk)
    rw [he]; linarith [atOdd k]

  let primes (D : ℕ) := (odds D).filter Nat.Prime

  have mass_eq_inv_totient {d D : ℕ} (hd : d ∈ odds D) :
      mass (primes D) d = 1 / (d.totient:ℝ) := by
    classical
    obtain ⟨hi,ho⟩ := mem_filter.mp hd
    obtain ⟨hd1,hdD⟩ := mem_Icc.mp hi
    have hd0 : d ≠ 0 := by omega
    have hsub : d.primeFactors ⊆ primes D := by
      intro p hp
      obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
      have hop : Odd p := by
        obtain ⟨m,hm⟩ := hdiv
        rw [hm] at ho
        exact (Nat.odd_mul.mp ho).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨hpr.one_lt.le,(Nat.le_of_dvd hd1 hdiv).trans hdD⟩,hop⟩,hpr⟩
    have prodEq := prod_subset (f := fun p => factor p d) hsub (by
      intro p hp hn
      have hpr := (mem_filter.mp hp).2
      have hnd : ¬ p ∣ d := fun hh => hn (Nat.mem_primeFactors.mpr ⟨hpr,hh,hd0⟩)
      simp [factor,hnd])
    have he : (∏ p ∈ d.primeFactors, factor p d) =
        (∏ p ∈ d.primeFactors, (1-(p:ℝ)⁻¹))⁻¹ := by
      rw [← prod_inv_distrib]
      apply prod_congr rfl
      intro p hp
      obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
      have hpr' : (1:ℝ) < p := by exact_mod_cast hpr.one_lt
      have hpos : (0:ℝ) < p := by linarith
      simp only [factor, if_pos hdiv]
      have hminus : (p:ℝ)-1 ≠ 0 := by linarith
      field_simp [hminus]
      ring
    have ht := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors d)
    push_cast at ht
    unfold mass
    rw [← prodEq, he, ht]
    simp [div_eq_mul_inv, mul_comm]

  have increases_le (D : ℕ) : (∏ p ∈ primes D, increase p) ≤ 3/2 := by
    classical
    let idx (p : ℕ) := (p-3)/2
    let g (i : ℕ) : ℝ := 1 + 1 / (2*((i:ℝ)+1)*(2*((i:ℝ)+1)+1))
    have recov {p : ℕ} (hp : p ∈ primes D) : 2*(idx p + 1)+1 = p := by
      obtain ⟨ho,hpr⟩ := mem_filter.mp hp
      have hodd := Nat.odd_iff.mp (mem_filter.mp ho).2
      have := hpr.two_le
      dsimp [idx]; omega
    have hi : Set.InjOn idx (primes D : Set ℕ) := by
      intro p hp q hq e
      exact (recov hp).symm.trans ((congrArg (fun j => 2*(j+1)+1) e).trans (recov hq))
    have hsub : (primes D).image idx ⊆ range D := by
      intro i h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
      apply mem_range.mpr
      have := recov hp
      omega
    calc
      _ = ∏ i ∈ (primes D).image idx, g i := by
        rw [prod_image hi]
        apply prod_congr rfl
        intro p hp
        have hr : (p:ℝ) = 2*((idx p:ℝ)+1)+1 := by exact_mod_cast (recov hp).symm
        unfold increase g
        rw [hr]; ring_nf
      _ ≤ ∏ i ∈ range D, g i := prod_le_prod_of_subset_of_one_le hsub
        (fun i _ => by dsimp [g]; positivity)
        (fun i _ _ => by dsimp [g]; exact le_add_of_nonneg_right (by positivity))
      _ ≤ _ := odd_factor_product_le D

  -- The weight estimate used by the large branch, for every cutoff.
  have weight_bound {n : ℕ} (hn : Even n) (D : ℕ) :
      weight n D ≤ 3/2 * Real.log D * (1 + Real.log D/2) := by
    classical
    let Q := primes D
    have hQ : ∀ p ∈ Q, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
    have hL := Real.log_natCast_nonneg D
    have hw := (weight_le_oddWeight hn D).trans_eq (oddWeight_eq_squarefree D)
    let S := ((Icc 2 D).filter Odd).filter Squarefree
    have hs : S ⊆ odds D := by
      intro d hd
      obtain ⟨hI,ho⟩ := mem_filter.mp (mem_filter.mp hd).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp hI).1; omega,(mem_Icc.mp hI).2⟩,ho⟩
    have hH : 0 ≤ ∑ d ∈ odds D, (1:ℝ)/d := sum_nonneg (fun _ _ => by positivity)
    calc
      _ ≤ ∑ d ∈ S, Real.log d / d.totient := hw
      _ ≤ ∑ d ∈ S, Real.log D * mass Q d := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp (hs hd)).1
        have hlog := Real.log_le_log (by exact_mod_cast (show 0 < d by omega) : (0:ℝ) < d)
          (show (d:ℝ) ≤ D by exact_mod_cast hu)
        rw [mass_eq_inv_totient (hs hd), mul_one_div]
        exact div_le_div_of_nonneg_right hlog (by positivity)
      _ ≤ ∑ d ∈ odds D, Real.log D * mass Q d :=
        sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => mul_nonneg hL (mass_nonneg hQ d))
      _ = Real.log D * ∑ d ∈ odds D, mass Q d := (mul_sum ..).symm
      _ ≤ Real.log D * ((∑ d ∈ odds D, (1:ℝ)/d) * ∏ p ∈ Q, increase p) :=
        mul_le_mul_of_nonneg_left (sieve_bound Q hQ D) hL
      _ ≤ Real.log D * ((∑ d ∈ odds D, (1:ℝ)/d) * (3/2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (increases_le D) hH) hL
      _ ≤ _ := by
        rw [mul_comm (∑ d ∈ odds D, (1:ℝ)/d), ← mul_assoc, mul_comm (Real.log D)]
        exact mul_le_mul_of_nonneg_left (odd_harmonic D) (by positivity)

  refine theta_step_of_bounds ?_ ?_ hDusart
  · intro n hn hmax he
    rw [oddWeight_eq_squarefree]
    exact hFinite n hn hmax he
  · intro n _ he
    exact weight_bound he (cutoff n)

end Assembly
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1
