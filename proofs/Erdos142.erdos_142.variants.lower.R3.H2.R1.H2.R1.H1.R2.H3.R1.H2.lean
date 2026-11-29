import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1
import Mathlib

namespace OMA.S18f
open Erdos142

theorem free_explicit {k : ℕ} (hk : 2 ≤ k) {S : Set ℕ} (hS : S.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  rintro ⟨a, d, hd, h⟩
  have hinj : Function.Injective (fun n : ℕ => a + n * d) := by
    intro x y hxy
    have : x * d = y * d := by simpa using hxy
    exact Nat.eq_of_mul_eq_mul_right hd this
  have hset : {x | ∃ (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞)), a + n • d = x} =
      ((Finset.range k).image (fun n : ℕ => a + n * d) : Set ℕ) := by
    ext x
    simp only [Set.mem_setOf_eq, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      Nat.cast_lt, exists_prop, smul_eq_mul]
  have h1 := hS {x | ∃ (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞)), a + n • d = x} (by
    rintro x ⟨n, hn, rfl⟩
    exact h n (by exact_mod_cast hn)) ⟨a, d, by
      show Set.encard _ = _
      rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
        Finset.card_range], rfl⟩
  have : k ≤ 1 := by exact_mod_cast h1
  omega

theorem explicit_free {k : ℕ} {S : Set ℕ}
    (h : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) : S.IsAPOfLengthFree k := by
  rintro t ht ⟨a, d, hcard, heq⟩
  by_contra hk
  have hk1 : (1 : ℕ∞) < (k : ℕ∞) := not_le.mp hk
  have hk2 : 1 < k := by exact_mod_cast hk1
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have ht1 : t = {a} := by
      rw [heq]
      ext x
      simp only [Set.mem_setOf_eq, smul_zero, add_zero, Set.mem_singleton_iff, exists_prop]
      constructor
      · rintro ⟨n, hn, rfl⟩; rfl
      · rintro rfl; exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
    have h1 : Set.encard t = 1 := by rw [ht1]; simp
    have h2 : Set.encard t = (k : ℕ∞) := hcard
    rw [h1] at h2
    have : (1 : ℕ) = k := by exact_mod_cast h2
    omega
  · refine h ⟨a, d, hd, fun i hi => ht ?_⟩
    rw [heq]
    exact ⟨i, by exact_mod_cast hi, by simp⟩

theorem bdd (k N : ℕ) : BddAbove {n | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = n} := by
  refine ⟨N, ?_⟩
  rintro n ⟨S, hS, -, rfl⟩
  simpa using Finset.card_le_card hS

theorem le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N :=
  le_csSup (bdd k N) ⟨S, hS, hf, rfl⟩

end OMA.S18f


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1.H2 := by
  classical
  intro q _ E hE
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hinj : Function.Injective (fun x : ZMod q => x.val + 1) := by
    intro x y hxy
    have : x.val = y.val := by simpa using hxy
    exact ZMod.val_injective q this
  have hsub : E.image (fun x : ZMod q => x.val + 1) ⊆ Finset.Icc 1 q := by
    intro n hn
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hn
    have := ZMod.val_lt x
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfree : ((E.image (fun x : ZMod q => x.val + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 5 := by
    refine OMA.S18f.explicit_free ?_
    rintro ⟨a, d, hd, h⟩
    have hmem : ∀ i : ℕ, i < 5 → ((a : ZMod q) - 1) + (i : ZMod q) * (d : ZMod q) ∈ E := by
      intro i hi
      have h1 := h i hi
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h1)
      have h2 : ((x.val + 1 : ℕ) : ZMod q) = ((a + i * d : ℕ) : ZMod q) := by rw [hxe]
      push_cast at h2
      rw [ZMod.natCast_zmod_val] at h2
      have : (a : ZMod q) - 1 + (i : ZMod q) * (d : ZMod q) = x := by
        linear_combination -h2
      rw [this]; exact hx
    have hd0 : (d : ZMod q) ≠ 0 := by
      intro h0
      have hdvd : q ∣ d := (ZMod.natCast_eq_zero_iff d q).mp h0
      have h4 := Finset.mem_Icc.mp (hsub (Finset.mem_coe.mp (h 4 (by norm_num))))
      have h0' := Finset.mem_Icc.mp (hsub (Finset.mem_coe.mp (h 0 (by norm_num))))
      have := Nat.le_of_dvd hd hdvd
      omega
    exact hE ⟨(a : ZMod q) - 1, (d : ZMod q), hd0, fun i hi => hmem i (by omega)⟩
  have := OMA.S18f.le_r hsub hfree
  rwa [Finset.card_image_of_injective _ hinj] at this
