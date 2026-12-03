import OMAStatements.S_mo_236562
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236562.main := by
  intro X F C h0 hadd hC p
  constructor
  · rintro ⟨c, hc, t, ht⟩
    have : p = c := by
      rw [← h0 p, ← neg_add_cancel t, hadd, ht, hC c hc]
    exact this ▸ hc
  · intro hp
    exact ⟨p, hp, 0, h0 p⟩
