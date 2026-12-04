import OMAStatements.S_mo_392258
import Mathlib
open OMA.S_mo_392258
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392258.main) := by
  intro h
  have k (q : ℕ) (hq : q.Prime) (n : ℕ) : (q : ℤ) ∣ 2 ^ (n + 1) ↔ q = 2 := by
    norm_cast; exact ⟨fun h => (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h), by rintro rfl; exact dvd_pow_self 2 n.succ_ne_zero⟩
  have : quad 2 ≤ (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange := IntermediateField.adjoin_le_iff.2 fun z (hz : z ^ 2 = 2) => ⟨z.re, Complex.ext (by simp) (by
      have h1 := congrArg Complex.re hz; have h2 := congrArg Complex.im hz; simp [sq] at h1 h2 ⊢; nlinarith [sq_nonneg z.re, sq_nonneg z.im])⟩
  obtain ⟨r, hr⟩ := this (show Complex.I ∈ quad 2 by
    rw [← h (-1) 2 ⟨by simp, by decide, Nat.prime_two, fun q hq => by simpa [disc] using k q hq 1⟩ 2 ⟨by norm_num, by decide, Nat.prime_two, fun q hq => by simpa [disc] using k q hq 2⟩]
    exact IntermediateField.subset_adjoin ℚ _ (by simp [Complex.I_sq]))
  simpa using congrArg Complex.im hr
