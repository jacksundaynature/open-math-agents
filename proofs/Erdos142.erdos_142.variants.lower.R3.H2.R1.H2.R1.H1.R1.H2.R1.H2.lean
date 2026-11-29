import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

open Finset in
theorem OMA.block_sum (f : ℕ → ℝ) (P : ℕ) (c : ℝ) (q : ℕ)
    (h : ∀ m < q, ∑ i ∈ range P, f (m * P + i) ≤ c) :
    ∑ i ∈ range (q * P), f i ≤ q * c := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add]
    have h1 := ih (fun m hm => h m (by omega))
    have h2 := h q (by omega)
    push_cast
    linarith

open Finset Real in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x a N f hx ha hN hf hmean
  have hNpos : (0 : ℝ) < N := (exp_pos _).trans_le hN
  have hN0 : 0 < N := by exact_mod_cast hNpos
  set T : ℝ := N * exp (-x) with hT
  have hex : x + 1 ≤ exp x := add_one_le_exp x
  have hF1 : 2 * exp x + 2 ≤ T := by
    have h1 : exp (2 * x + 2) ≤ N := le_trans (exp_le_exp.mpr (by nlinarith)) hN
    have h2 : exp (2 * x + 2) * exp (-x) = exp x * exp 2 := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have h3 : (3 : ℝ) ≤ exp 2 := by linarith [add_one_le_exp (2 : ℝ)]
    have h4 : exp (2 * x + 2) * exp (-x) ≤ T := by
      rw [hT]; exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    nlinarith [exp_pos x]
  set l2 : ℝ := exp (-((2 + x) ^ 2)) * N * exp x with hl2
  have hl2T : 4 * l2 ≤ T := by
    have h1 : exp (-((2 + x) ^ 2)) * exp x * 4 ≤ exp (-x) := by
      have h2 : exp (-((2 + x) ^ 2)) * exp x = exp (-x) * exp (-(x ^ 2 + 2 * x + 4)) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      have h3 : exp (-(x ^ 2 + 2 * x + 4)) * 4 ≤ 1 := by
        have h4 : (4 : ℝ) ≤ exp (x ^ 2 + 2 * x + 4) := by
          have := add_one_le_exp (x ^ 2 + 2 * x + 4)
          nlinarith
        have h5 : exp (-(x ^ 2 + 2 * x + 4)) * exp (x ^ 2 + 2 * x + 4) = 1 := by
          rw [← exp_add, show -(x ^ 2 + 2 * x + 4) + (x ^ 2 + 2 * x + 4) = (0 : ℝ) by ring,
            exp_zero]
        nlinarith [exp_pos (-(x ^ 2 + 2 * x + 4))]
      rw [h2]
      nlinarith [exp_pos (-x)]
    rw [hl2, hT]
    nlinarith
  have hl2pos : 0 ≤ l2 := by positivity
  set n : ℕ := ⌈max (exp x) l2⌉₊ with hn
  have hmaxpos : 0 < max (exp x) l2 := lt_max_of_lt_left (exp_pos x)
  have hn0 : n ≠ 0 := by
    rw [hn]; exact (Nat.ceil_pos.mpr hmaxpos).ne'
  have hnle : max (exp x) l2 ≤ n := Nat.le_ceil _
  have hnlt : (n : ℝ) < max (exp x) l2 + 1 := Nat.ceil_lt_add_one hmaxpos.le
  obtain ⟨p, hp, hnp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul n hn0
  have hnpR : (n : ℝ) < p := by exact_mod_cast hnp
  have hp2R : (p : ℝ) ≤ 2 * n := by exact_mod_cast hp2
  have hpT : (p : ℝ) ≤ T := by
    rcases max_cases (exp x) l2 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hnlt <;> linarith
  have hTN : T ≤ N := by
    rw [hT]
    have : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    nlinarith
  have hpN : p ≤ N := by exact_mod_cast hpT.trans hTN
  have hppos : 0 < p := hp.pos
  have hpposR : (0 : ℝ) < p := by exact_mod_cast hppos
  set q := N / p with hq
  have hqp : q * p ≤ N := Nat.div_mul_le_self N p
  have hrem : N - q * p < p := by
    have := Nat.mod_lt N hppos
    have h2 : p * (N / p) + N % p = N := Nat.div_add_mod N p
    have h3 : (N / p) * p = p * (N / p) := mul_comm _ _
    rw [hq]
    omega
  have hexP : exp x ≤ p := le_trans ((le_max_left _ _).trans hnle) hnpR.le
  have hl2P : l2 ≤ p := le_trans ((le_max_right _ _).trans hnle) hnpR.le
  have hfin : exp (-((2 + x) ^ 2)) * N ≤ exp (-x) * p := by
    have h1 : exp (-((2 + x) ^ 2)) * N = l2 * exp (-x) := by
      rw [hl2, mul_assoc, mul_assoc, ← exp_add]; simp
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_left hl2P (exp_pos _).le
  by_contra hcon
  have hall : ∀ m < q, ∑ i ∈ range p, f (m * p + i) ≤ a * p := by
    intro m hm
    by_contra hlt
    apply hcon
    refine ⟨p, m, hp, hexP, ?_, hfin, ?_⟩
    · calc (m + 1) * p ≤ q * p := Nat.mul_le_mul_right p hm
        _ ≤ N := hqp
    · rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_eq_sum_range (fun i => f (m * p + i)) p,
        Fintype.card_fin, le_div_iff₀ hpposR]
      linarith [not_le.mp hlt]
  have hblocks := OMA.block_sum f p (a * p) q hall
  have hsplit : ∑ i ∈ range N, f i =
      ∑ i ∈ range (q * p), f i + ∑ i ∈ range (N - q * p), f (q * p + i) := by
    rw [← sum_range_add]
    congr 2
    omega
  have htail : ∑ i ∈ range (N - q * p), f (q * p + i) ≤ (N - q * p : ℕ) := by
    calc ∑ i ∈ range (N - q * p), f (q * p + i) ≤ ∑ i ∈ range (N - q * p), (1 : ℝ) := by
          apply sum_le_sum
          intro i hi
          apply hf
          have := mem_range.mp hi
          omega
      _ = (N - q * p : ℕ) := by simp
  rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_eq_sum_range f N, Fintype.card_fin,
    le_div_iff₀ hNpos] at hmean
  have hremR : ((N - q * p : ℕ) : ℝ) < p := by exact_mod_cast hrem
  have hqpR : (q : ℝ) * p ≤ N := by exact_mod_cast hqp
  have hTe : exp (-x) * N = T := by rw [hT]; ring
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hqpR)]
