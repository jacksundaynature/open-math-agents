import OMAReductions.R_oeis_a224487_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a224487_R1.H1 := by
  intro n h1 hn
  interval_cases n
  · refine ⟨2, by decide, by decide, ?_⟩
    have h : OMA.S_oeis_a224487.S 2 2 = 3 := by decide
    rw [h]; norm_num
  · refine ⟨4, by decide, by decide, ?_⟩
    have h : OMA.S_oeis_a224487.S 3 4 = 37 := by decide
    rw [h]; norm_num
  · refine ⟨4, by decide, by decide, ?_⟩
    have h : OMA.S_oeis_a224487.S 4 4 = 229 := by decide
    rw [h]; norm_num
  · refine ⟨6, by decide, by decide, ?_⟩
    have h : OMA.S_oeis_a224487.S 5 6 = 7207 := by decide
    rw [h]; norm_num
  · refine ⟨10, by decide, by decide, ?_⟩
    have h : OMA.S_oeis_a224487.S 6 10 = 853211 := by decide
    rw [h]; norm_num
