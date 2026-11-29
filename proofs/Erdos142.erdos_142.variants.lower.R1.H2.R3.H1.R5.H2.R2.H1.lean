import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2
import Mathlib

namespace OMA.AgentHb

open Finset

theorem dc (N r m : ℕ) (p : Finset ℕ → Prop) [DecidablePred p]
    (hp : ∀ S T : Finset ℕ, T ⊆ S → p S → p T) (hrm : r ≤ m) (_hmN : m ≤ N) :
    N.choose r * (((Icc 1 N).powersetCard m).filter p).card ≤
      N.choose m * (((Icc 1 N).powersetCard r).filter p).card := by
  set Fm := ((Icc 1 N).powersetCard m).filter p with hFm
  set Fr := ((Icc 1 N).powersetCard r).filter p with hFr
  have h1 : Fm.card * m.choose r ≤ Fr.card * (N - r).choose (m - r) := by
    apply Finset.card_mul_le_card_mul (fun S R : Finset ℕ => R ⊆ S)
    · intro S hS
      rw [hFm, mem_filter, mem_powersetCard] at hS
      obtain ⟨⟨hSI, hSc⟩, hpS⟩ := hS
      have hsub : S.powersetCard r ⊆ Fr.bipartiteAbove (fun S R : Finset ℕ => R ⊆ S) S := by
        intro R hR
        rw [mem_powersetCard] at hR
        rw [mem_bipartiteAbove, hFr, mem_filter, mem_powersetCard]
        exact ⟨⟨⟨hR.1.trans hSI, hR.2⟩, hp S R hR.1 hpS⟩, hR.1⟩
      have := card_le_card hsub
      rwa [card_powersetCard, hSc] at this
    · intro R hR
      rw [hFr, mem_filter, mem_powersetCard] at hR
      obtain ⟨⟨hRI, hRc⟩, -⟩ := hR
      have hT : ((Icc 1 N \ R).powersetCard (m - r)).card = (N - r).choose (m - r) := by
        rw [card_powersetCard, card_sdiff_of_subset hRI, Nat.card_Icc, hRc]
        congr 1
      rw [← hT]
      apply card_le_card_of_injOn (fun S => S \ R)
      · intro S hS
        have hS' := mem_coe.mp hS
        rw [mem_bipartiteBelow, hFm, mem_filter, mem_powersetCard] at hS'
        obtain ⟨⟨⟨hSI, hSc⟩, -⟩, hRS⟩ := hS'
        rw [mem_coe, mem_powersetCard]
        refine ⟨sdiff_subset_sdiff hSI le_rfl, ?_⟩
        rw [card_sdiff_of_subset hRS, hSc, hRc]
      · intro S hS S' hS' h
        have hS1 := (mem_filter.mp (mem_coe.mp hS)).2
        have hS2 := (mem_filter.mp (mem_coe.mp hS')).2
        have e1 := sdiff_union_of_subset hS1
        have e2 := sdiff_union_of_subset hS2
        simp only at h
        rw [← e1, ← e2, h]
  have hc := Nat.choose_mul (n := N) hrm
  have hpos : 0 < m.choose r := Nat.choose_pos hrm
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc N.choose r * Fm.card * m.choose r = N.choose r * (Fm.card * m.choose r) := by ring
    _ ≤ N.choose r * (Fr.card * (N - r).choose (m - r)) := Nat.mul_le_mul_left _ h1
    _ = Fr.card * (N.choose r * (N - r).choose (m - r)) := by ring
    _ = N.choose m * Fr.card * m.choose r := by rw [← hc]; ring

end OMA.AgentHb

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2.H1 := by
  classical
  intro k N r m hrm hmN
  refine @OMA.AgentHb.dc N r m _ _ ?_ hrm hmN
  intro S T hTS hS U hU hap
  exact hS U (hU.trans (Finset.coe_subset.mpr hTS)) hap
