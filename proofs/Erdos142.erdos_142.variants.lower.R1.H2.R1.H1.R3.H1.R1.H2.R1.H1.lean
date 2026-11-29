import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H2_R1
import Mathlib

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H2_R1.H1 := by
  intro M F G b t
  have e : (𝔼 i : Fin M, (F i - b) * G i) = (𝔼 i : Fin M, F i * G i) - b * (𝔼 i : Fin M, G i) := by
    rw [Finset.mul_expect, ← Finset.expect_sub_distrib]
    congr 1
    ext i
    ring
  rw [e]
  constructor <;> intro h <;> linarith
