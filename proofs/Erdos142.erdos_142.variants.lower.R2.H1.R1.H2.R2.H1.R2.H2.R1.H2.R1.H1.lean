import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R1.H1 := by
  classical
  intro N A hN hA
  obtain ⟨S, hS, hcard, hfree⟩ := addRothNumber_spec (Finset.Ico 1 (N + 1))
  rw [addRothNumber_Ico, Nat.add_sub_cancel] at hcard
  have hS' : S ⊆ Finset.Icc 1 N := by
    intro x hx
    have := Finset.mem_Ico.mp (hS hx)
    exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
  have hfree' : ∀ x d : ℕ, 0 < d → x ∈ S → x + d ∈ S → x + 2 * d ∉ S := by
    intro x d hd hx hxd hx2
    have := hfree (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hxd) (Finset.mem_coe.mpr hx2)
      (by ring)
    omega
  obtain ⟨B, hBA, hle, hB⟩ := Extract142.reflected hN A S hA hS' hfree'
  have hB3 : ThreeAPFree (B : Set ℕ) := by
    intro a ha b hb c hc habc
    have ha' : a ∈ B := Finset.mem_coe.mp ha
    have hb' : b ∈ B := Finset.mem_coe.mp hb
    have hc' : c ∈ B := Finset.mem_coe.mp hc
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine hB a (b - a) (by omega) ha' ?_ ?_
      · rwa [show a + (b - a) = b by omega]
      · rwa [show a + 2 * (b - a) = c by omega]
    · refine hB c (b - c) (by omega) hc' ?_ ?_
      · rwa [show c + (b - c) = b by omega]
      · rwa [show c + 2 * (b - c) = a by omega]
  have hBle : B.card ≤ addRothNumber A := hB3.le_addRothNumber hBA
  rw [← hcard]
  calc A.card * S.card ≤ 2 * N * B.card := hle
    _ ≤ 2 * N * addRothNumber A := Nat.mul_le_mul_left _ hBle
