import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1
import Mathlib

theorem OMA.free_of_no_step {A : Set ℕ} {k : ℕ}
    (h : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) : A.IsAPOfLengthFree k := by
  intro t ht hap
  by_contra hk
  have hk1 : 1 < k := by
    have : (1 : ℕ∞) < (k : ℕ∞) := lt_of_not_ge hk
    exact_mod_cast this
  obtain ⟨a, d, hcard, heq⟩ := hap
  apply h
  have hmem : ∀ i < k, a + i * d ∈ t := by
    intro i hi
    rw [heq]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  refine ⟨a, d, ?_, fun i hi => ht (hmem i hi)⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exfalso
    have hsub : t ⊆ {a} := by
      rw [heq]
      rintro x ⟨n, _, rfl⟩
      simp
    have hfin : t.Finite := (Set.finite_singleton a).subset hsub
    have hle : t.ncard ≤ 1 := by
      have := Set.ncard_le_ncard hsub (Set.finite_singleton a)
      simpa using this
    have hc : ENat.card t = (t.ncard : ℕ∞) := by
      have := hfin.fintype
      rw [Set.ncard_eq_toFinset_card', ENat.card_eq_coe_fintype_card, Set.toFinset_card]
    rw [hc] at hcard
    have : t.ncard = k := by exact_mod_cast hcard
    omega
  · exact hd

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1.H2 := by
  intro K N A hN hA hfree hup hlow
  have hr : 1 ≤ Erdos142.r 3 N := by
    have hS : ({1} : Finset ℕ) ⊆ Finset.Icc 1 N := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_Icc.mpr ⟨le_refl _, hN⟩
    have hfr : ((({1} : Finset ℕ)) : Set ℕ).IsAPOfLengthFree 3 := by
      apply OMA.free_of_no_step
      rintro ⟨a, d, hd, hmem⟩
      have h0 := hmem 0 (by norm_num)
      have h1 := hmem 1 (by norm_num)
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at h0 h1
      omega
    have := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard hS hfr
    simpa using this
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hrR : (1 : ℝ) ≤ (Erdos142.r 3 N : ℝ) := by exact_mod_cast hr
  set r : ℝ := (Erdos142.r 3 N : ℝ) with hrdef
  have hx : 0 ≤ r / N := by positivity
  have hpow : ((r / N) ^ (2 / 3 : ℝ)) ^ 3 = (r / N) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hL : (((K : ℝ) + 1) * (N : ℝ) * (r / (N : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 =
      ((K : ℝ) + 1) ^ 3 * N * r ^ 2 := by
    rw [mul_pow, hpow]
    field_simp
  rw [hL] at hlow
  have hupR : (A.card : ℝ) ^ 3 ≤ (K : ℝ) * N * r ^ 2 := by
    rw [hrdef]
    exact_mod_cast hup
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hpos : 0 < (N : ℝ) * r ^ 2 := by positivity
  have h3 : (K : ℝ) < ((K : ℝ) + 1) ^ 3 := by
    have e : ((K : ℝ) + 1) ^ 3 = (K : ℝ) ^ 3 + 3 * (K : ℝ) ^ 2 + 3 * K + 1 := by ring
    rw [e]
    nlinarith [pow_nonneg hK 3, pow_nonneg hK 2]
  have h4 := mul_lt_mul_of_pos_right h3 hpos
  nlinarith
