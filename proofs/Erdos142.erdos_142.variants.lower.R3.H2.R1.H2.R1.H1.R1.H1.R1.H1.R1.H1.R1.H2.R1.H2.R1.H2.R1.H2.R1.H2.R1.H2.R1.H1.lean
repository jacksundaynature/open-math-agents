import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.S18t
open Set

theorem tri (d : ℕ) (P : (i : Fin d) → (Fin i.val → ℤ) → ℝ) (φ : (Fin d → ℝ) → ℝ)
    (h01 : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hs : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) :
    (∑' z : Fin d → ℤ, φ (fun i => (z i : ℝ) - P i (fun j => z (j.castLE i.isLt.le))))
      ∈ Icc (0 : ℝ) 1 := by
  have uniq : ∀ z z' : Fin d → ℤ,
      φ (fun i => (z i : ℝ) - P i (fun j => z (j.castLE i.isLt.le))) ≠ 0 →
      φ (fun i => (z' i : ℝ) - P i (fun j => z' (j.castLE i.isLt.le))) ≠ 0 → z = z' := by
    intro z z' hz hz'
    have key : ∀ n : ℕ, ∀ i : Fin d, i.val = n → z i = z' i := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i hi
        have hfun : (fun j : Fin i.val => z (j.castLE i.isLt.le))
            = (fun j : Fin i.val => z' (j.castLE i.isLt.le)) := by
          funext j
          exact ih j.val (by rw [← hi]; exact j.isLt) (j.castLE i.isLt.le) rfl
        have h1 : |(z i : ℝ) - P i (fun j : Fin i.val => z (j.castLE i.isLt.le))| ≤ 1 / 4 :=
          hs _ hz i
        have h2 : |(z' i : ℝ) - P i (fun j : Fin i.val => z' (j.castLE i.isLt.le))| ≤ 1 / 4 :=
          hs _ hz' i
        rw [hfun] at h1
        rw [abs_le] at h1 h2
        have h3 : |((z i - z' i : ℤ) : ℝ)| < 1 := by
          rw [abs_lt]; push_cast; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        have h4 : |z i - z' i| < 1 := by exact_mod_cast h3
        have h5 := Int.abs_lt_one_iff.mp h4
        omega
    funext i
    exact key i.val i rfl
  by_cases hex : ∃ z0 : Fin d → ℤ,
      φ (fun i => (z0 i : ℝ) - P i (fun j => z0 (j.castLE i.isLt.le))) ≠ 0
  · obtain ⟨z0, hz0⟩ := hex
    rw [tsum_eq_single z0 (fun z hz => by
      by_contra hne
      exact hz (uniq z z0 hne hz0))]
    exact h01 _
  · have hz : ∀ z0 : Fin d → ℤ,
        φ (fun i => (z0 i : ℝ) - P i (fun j => z0 (j.castLE i.isLt.le))) = 0 :=
      fun z0 => not_not.mp fun h => hex ⟨z0, h⟩
    simp [hz]

end OMA.S18t

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro d P φ h01 hs
  exact OMA.S18t.tri d P φ h01 hs
