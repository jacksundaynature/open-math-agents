import OMAStatements.S_mo_351777
import Mathlib
open OMA.S_mo_351777

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351777.main) := by
  intro h
  obtain ⟨s, t, -, hc⟩ := h ⟨1, 0, 0, 0, 0, 0⟩ ⟨0, 1, 0, 0, 0, 0⟩ (fun s t e => by simpa [Conic.pencil] using e)
    ((Set.finite_singleton ![0, 0, 1]).subset fun p ⟨⟨i, hi⟩, hx, hy⟩ => by
      simp [Conic.eval] at hx hy; funext j; fin_cases j <;> fin_cases i <;> simp_all)
  simpa [Conic.pencil] using hc ![0, 0, 1] (fun e => by simpa using congrFun e 2) (by simp [Conic.pencil, Conic.eval])
