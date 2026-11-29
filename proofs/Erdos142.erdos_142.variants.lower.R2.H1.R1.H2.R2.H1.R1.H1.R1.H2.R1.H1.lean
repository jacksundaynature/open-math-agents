import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.S14H

lemma ap3 {t : Set ℕ} (h : t.IsAPOfLength 3) : ∃ a d : ℕ, 0 < d ∧ a ∈ t ∧ a + d ∈ t ∧ a + 2 * d ∈ t ∧
    ∀ x ∈ t, x = a ∨ x = a + d ∨ x = a + 2 * d := by
  obtain ⟨a, d, hc, ht⟩ := h
  have hmem : ∀ n : ℕ, n < 3 → a + n * d ∈ t := by
    intro n hn
    rw [ht]
    exact ⟨n, by exact_mod_cast hn, by simp⟩
  have hd : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have e : t = {a} := by
      rw [ht, hd0]
      ext x
      constructor
      · rintro ⟨n, -, rfl⟩
        simp
      · rintro rfl
        exact ⟨0, by norm_num, by simp⟩
    rw [e] at hc
    simp at hc
  refine ⟨a, d, hd, by simpa using hmem 0 (by norm_num), by simpa using hmem 1 (by norm_num),
    hmem 2 (by norm_num), ?_⟩
  intro x hx
  rw [ht] at hx
  obtain ⟨n, hn, rfl⟩ := hx
  have hn' : n < 3 := by exact_mod_cast hn
  interval_cases n <;> simp

end OMA.S14H

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro q D A B hA hB hIJ
  let t : Fin q → Finset (Fin q) := fun i => Finset.univ.filter (fun j => ¬ ∃ a d : ℕ, 0 < d ∧ a ≤ D ∧ D < a + 2 * d ∧ a ∈ A i ∪ B j ∧
      a + d ∈ A i ∪ B j ∧ a + 2 * d ∈ A i ∪ B j)
  have hall : ∀ s : Finset (Fin q), s.card ≤ (s.biUnion t).card := by
    intro s
    by_contra hlt
    have hc : q < s.card + ((s.biUnion t)ᶜ).card := by
      rw [Finset.card_compl, Fintype.card_fin]
      have h1 := Finset.card_le_univ (s.biUnion t)
      rw [Fintype.card_fin] at h1
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := hIJ s (s.biUnion t)ᶜ hc
    apply Finset.mem_compl.mp hj
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  obtain ⟨σ, hσ, hσt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hsurj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ
  refine ⟨fun i => A i ∪ B (σ i), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hxi⟩
    · obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp h
      obtain ⟨i, rfl⟩ := hsurj j
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hxj⟩
  · intro i T hT hAP
    have hnc : ¬ ∃ a d : ℕ, 0 < d ∧ a ≤ D ∧ D < a + 2 * d ∧ a ∈ A i ∪ B (σ i) ∧
        a + d ∈ A i ∪ B (σ i) ∧ a + 2 * d ∈ A i ∪ B (σ i) := (Finset.mem_filter.mp (hσt i)).2
    obtain ⟨a, d, hd, h0, h1, h2, h3⟩ := OMA.S14H.ap3 hAP
    have hmemU : ∀ x ∈ T, x ∈ A i ∪ B (σ i) := fun x hx => Finset.mem_coe.mp (hT hx)
    have hAr : ∀ x ∈ A i, 1 ≤ x ∧ x ≤ D := fun x hx => Finset.mem_Icc.mp ((hA i).1 hx)
    have hBr : ∀ x ∈ B (σ i), D + 1 ≤ x ∧ x ≤ 2 * D := fun x hx => Finset.mem_Icc.mp ((hB (σ i)).1 hx)
    by_cases hlow : a + 2 * d ≤ D
    · have hsub : T ⊆ ((A i : Finset ℕ) : Set ℕ) := by
        intro x hx
        rcases Finset.mem_union.mp (hmemU x hx) with h | h
        · exact Finset.mem_coe.mpr h
        · have hb := hBr x h
          rcases h3 x hx with rfl | rfl | rfl <;> omega
      exact (hA i).2 T hsub hAP
    · by_cases hhigh : D < a
      · have hsub : T ⊆ ((B (σ i) : Finset ℕ) : Set ℕ) := by
          intro x hx
          rcases Finset.mem_union.mp (hmemU x hx) with h | h
          · have ha := hAr x h
            rcases h3 x hx with rfl | rfl | rfl <;> omega
          · exact Finset.mem_coe.mpr h
        exact (hB (σ i)).2 T hsub hAP
      · exfalso
        exact hnc ⟨a, d, hd, by omega, by omega, hmemU _ h0, hmemU _ h1, hmemU _ h2⟩
