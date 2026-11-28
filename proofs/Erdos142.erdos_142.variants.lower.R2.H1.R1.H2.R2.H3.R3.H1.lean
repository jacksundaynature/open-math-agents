import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3.H1 := by
  intro k _ N
  have h1 := OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_double_le k (2 * N)
  have h2 := OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_double_le k N
  have e : 4 * N = 2 * (2 * N) := by ring
  show Set.IsAPOfLengthFree.maxCard k (4 * N) ≤ 4 * Set.IsAPOfLengthFree.maxCard k N
  rw [e]
  omega
