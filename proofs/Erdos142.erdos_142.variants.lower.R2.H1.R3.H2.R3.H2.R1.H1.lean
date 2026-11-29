import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1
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

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1.H1 := by
  intro k k' N hk hkk'
  obtain ⟨S, hS, hfree, hcard⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2.extremizer (k := k) (by omega) N
  rw [← hcard]
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard hS
  apply OMA.free_of_no_step
  rintro ⟨a, d, hd, hmem⟩
  exact OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (k := k) (by omega) hfree
    ⟨a, d, hd, fun i hi => hmem i (by omega)⟩
