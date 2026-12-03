import OMAStatements.S_mo_201827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201827.main := by
  intro t x s ht
  constructor
  · rintro ⟨h1, h2⟩
    rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
    rcases abs_cases (x - t) with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
    rcases abs_cases (x - t / 2) with ⟨hz, _⟩ | ⟨hz, _⟩ <;> linarith
  · intro h
    rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
    rcases abs_cases (x - t) with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
    rcases abs_cases (x - t / 2) with ⟨hz, _⟩ | ⟨hz, _⟩ <;>
    constructor <;> linarith
