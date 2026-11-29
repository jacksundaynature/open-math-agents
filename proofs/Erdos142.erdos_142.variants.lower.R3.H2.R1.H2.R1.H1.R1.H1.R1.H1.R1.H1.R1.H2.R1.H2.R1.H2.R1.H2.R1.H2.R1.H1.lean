import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
open Real Set
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N _ p P ε a f φ v b hε ha hφ hv h
  have ha0 : 0 < a := (exp_pos _).trans_le ha
  have hb : b = true := by
    cases b with
    | true => rfl
    | false =>
      exfalso
      have h0 : (𝔼 u, ((if false = true then 1+φ u*(f u/a-1) else 1)-(1+ε))*v u) ≤ 𝔼 u : ZMod N, (0:ℝ) := by
        apply Finset.expect_le_expect
        intro u _
        have := hv u
        simp only [Bool.false_eq_true, if_false]
        nlinarith
      rw [Finset.expect_const Finset.univ_nonempty] at h0
      linarith [exp_pos (-P)]
  subst hb
  simp only [if_true] at h
  have key : a * (𝔼 u, ((1+φ u*(f u/a-1))-(1+ε))*v u) ≤ 𝔼 u, (f u-(1+ε)*a)*(φ u*v u) := by
    rw [Finset.mul_expect]
    apply Finset.expect_le_expect
    intro u _
    have e : a*(((1+φ u*(f u/a-1))-(1+ε))*v u) = (φ u*(f u-a)-ε*a)*v u := by
      field_simp
      ring
    rw [e]
    have h1 := (hφ u).1
    have h2 := (hφ u).2
    have h3 := hv u
    have : 0 ≤ ε*a*((1-φ u)*v u) := mul_nonneg (mul_nonneg hε ha0.le) (mul_nonneg (by linarith) h3)
    nlinarith
  refine le_trans ?_ key
  rw [neg_add, exp_add]
  exact mul_le_mul ha h.le (exp_pos _).le ha0.le
