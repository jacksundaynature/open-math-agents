import OMAStatements.S_mo_352172
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352172.main := by
  intro t x
  refine ⟨?_, ?_, ?_, by ring⟩
  · exact ((hasDerivAt_const t (x ^ 3)).sub
      (((hasDerivAt_id' t).const_mul 3).mul_const x)).congr_deriv (by ring)
  · exact ((hasDerivAt_pow 3 x).sub ((hasDerivAt_id' x).const_mul (3 * t))).congr_deriv
      (by push_cast; ring)
  · exact (((hasDerivAt_pow 2 x).const_mul 3).sub_const (3 * t)).congr_deriv
      (by push_cast; ring)
