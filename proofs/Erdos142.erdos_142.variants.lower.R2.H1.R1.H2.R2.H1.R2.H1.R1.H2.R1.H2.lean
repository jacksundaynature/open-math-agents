import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1.H2 := by
  intro F
  induction F using Finset.induction_on with
  | empty => intro _; exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | insert e F he ih =>
    intro h
    obtain ⟨P, hPF, hdis, hcard, hcov⟩ := ih (fun e' he' => h e' (Finset.mem_insert_of_mem he'))
    by_cases hx : ∃ x ∈ e, x ∈ P.biUnion id
    · refine ⟨P, hPF.trans (Finset.subset_insert _ _), hdis, hcard, ?_⟩
      intro e' he'
      rcases Finset.mem_insert.mp he' with rfl | he'
      · exact hx
      · exact hcov e' he'
    · simp only [not_exists, not_and] at hx
      have heP : e ∉ P := fun hmem => by
        obtain ⟨x, hx'⟩ := (h e (Finset.mem_insert_self _ _)).1
        exact hx x hx' (Finset.mem_biUnion.mpr ⟨e, hmem, hx'⟩)
      refine ⟨insert e P, Finset.insert_subset_insert _ hPF, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert]
        apply Set.PairwiseDisjoint.insert hdis
        intro e' he' _
        show Disjoint e e'
        rw [Finset.disjoint_left]
        intro x hxe hxe'
        exact hx x hxe (Finset.mem_biUnion.mpr ⟨e', he', hxe'⟩)
      · rw [Finset.biUnion_insert, Finset.card_insert_of_notMem heP]
        have h1 := Finset.card_union_le (id e) (P.biUnion id)
        have h2 := (h e (Finset.mem_insert_self _ _)).2
        simp only [id] at h1 h2 hcard ⊢
        omega
      · intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | he'
        · obtain ⟨x, hx'⟩ := (h e' (Finset.mem_insert_self _ _)).1
          exact ⟨x, hx', by rw [Finset.biUnion_insert]; exact Finset.mem_union_left _ hx'⟩
        · obtain ⟨x, hx1, hx2⟩ := hcov e' he'
          exact ⟨x, hx1, by rw [Finset.biUnion_insert]; exact Finset.mem_union_right _ hx2⟩
