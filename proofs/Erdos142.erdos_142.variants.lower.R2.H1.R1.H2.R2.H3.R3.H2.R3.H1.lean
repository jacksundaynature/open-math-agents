import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R3
import Mathlib

namespace OMA.GVN
open Finset

noncomputable def N {p : ℕ} [NeZero p] : ℕ → (ZMod p → ℝ) → ℝ
  | 0, F => ∑ y, F y
  | (m+1), F => ∑ t, N m (fun z => F z * F (z + t))

lemma pmean {ι : Type*} [Fintype ι] (P : ℝ) (hP : P = Fintype.card ι) : ∀ (m : ℕ) (a : ι → ℝ),
    P * (∑ h, a h) ^ (2 ^ m) ≤ P ^ (2 ^ m) * ∑ h, a h ^ (2 ^ m)
  | 0, a => by simp
  | (m+1), a => by
    have hP0 : 0 ≤ P := by rw [hP]; positivity
    have h1 : (∑ h, a h) ^ 2 ≤ P * ∑ h, a h ^ 2 := by
      rw [hP]; simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
    have h2 := pmean P hP m (fun h => a h ^ 2)
    calc P * (∑ h, a h) ^ (2 ^ (m+1)) = P * ((∑ h, a h) ^ 2) ^ (2 ^ m) := by
          rw [← pow_mul, pow_succ, mul_comm (2 ^ m) 2]
      _ ≤ P * (P * ∑ h, a h ^ 2) ^ (2 ^ m) := by gcongr
      _ = P ^ (2 ^ m) * (P * (∑ h, a h ^ 2) ^ (2 ^ m)) := by rw [mul_pow]; ring
      _ ≤ P ^ (2 ^ m) * (P ^ (2 ^ m) * ∑ h, (a h ^ 2) ^ (2 ^ m)) := by gcongr
      _ = P ^ (2 ^ (m+1)) * ∑ h, a h ^ (2 ^ (m+1)) := by
          rw [← mul_assoc, ← pow_add]
          congr 1
          · congr 1; ring
          · exact Finset.sum_congr rfl fun h _ => by rw [← pow_mul, pow_succ, mul_comm (2 ^ m) 2]

lemma cs_step {p : ℕ} [NeZero p] (G : ZMod p → ℝ) (hG : ∀ x, |G x| ≤ 1) (a : ZMod p)
    (K : ZMod p → ZMod p → ℝ) :
    (∑ y, ∑ d, G (y + a * d) * K y d) ^ 2 ≤
      (p : ℝ) * ∑ h, ∑ y, ∑ d, K y d * K (y - a * h) (d + h) := by
  have e1 : ∑ y, ∑ d, G (y + a * d) * K y d = ∑ y, G y * ∑ d, K (y - a * d) d := by
    calc ∑ y, ∑ d, G (y + a * d) * K y d = ∑ d, ∑ y, G (y + a * d) * K y d := Finset.sum_comm
      _ = ∑ d, ∑ y, G y * K (y - a * d) d := by
          refine Finset.sum_congr rfl fun d _ => ?_
          refine Fintype.sum_equiv (Equiv.addRight (a * d)) _ _ fun y => ?_
          simp only [Equiv.coe_addRight, add_sub_cancel_right]
      _ = ∑ y, ∑ d, G y * K (y - a * d) d := Finset.sum_comm
      _ = ∑ y, G y * ∑ d, K (y - a * d) d := by simp_rw [Finset.mul_sum]
  have e2 : ∑ y, (∑ d, K (y - a * d) d) ^ 2 = ∑ h, ∑ y, ∑ d, K y d * K (y - a * h) (d + h) := by
    calc ∑ y, (∑ d, K (y - a * d) d) ^ 2
        = ∑ y, ∑ d, ∑ h, K (y - a * d) d * K (y - a * d - a * h) (d + h) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [pow_two, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          refine (Fintype.sum_equiv (Equiv.addLeft d) _ _ fun h => ?_).symm
          simp only [Equiv.coe_addLeft]
          rw [show y - a * (d + h) = y - a * d - a * h by ring]
      _ = ∑ d, ∑ y, ∑ h, K (y - a * d) d * K (y - a * d - a * h) (d + h) := Finset.sum_comm
      _ = ∑ d, ∑ y, ∑ h, K y d * K (y - a * h) (d + h) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          exact Fintype.sum_equiv (Equiv.subRight (a * d)) _ _ fun y => rfl
      _ = ∑ d, ∑ h, ∑ y, K y d * K (y - a * h) (d + h) :=
          Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ h, ∑ d, ∑ y, K y d * K (y - a * h) (d + h) := Finset.sum_comm
      _ = ∑ h, ∑ y, ∑ d, K y d * K (y - a * h) (d + h) :=
          Finset.sum_congr rfl fun h _ => Finset.sum_comm
  have hG2 : ∑ y, G y ^ 2 ≤ (p : ℝ) := by
    calc ∑ y, G y ^ 2 ≤ ∑ _y : ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => by
            have := hG y
            rw [abs_le] at this
            nlinarith [this.1, this.2]
      _ = p := by simp [ZMod.card]
  rw [e1, ← e2]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_right hG2 (Finset.sum_nonneg fun y _ => sq_nonneg _)

theorem gvn {p : ℕ} [Fact p.Prime] : ∀ (m : ℕ) (F : ZMod p → ℝ) (a0 : ZMod p)
    (G : Fin m → ZMod p → ℝ) (a : Fin m → ZMod p), (∀ i x, |G i x| ≤ 1) → (∀ i, a i ≠ a0) →
    (p : ℝ) ^ (m + 1) * (∑ y, ∑ d, F (y + a0 * d) * ∏ i, G i (y + a i * d)) ^ (2 ^ m) ≤
      (p : ℝ) ^ (2 ^ (m + 1)) * N m F
  | 0, F, a0, G, a, _, _ => by
    have h0 : ∑ y : ZMod p, ∑ d : ZMod p, F (y + a0 * d) = (p : ℝ) * ∑ y, F y := by
      rw [Finset.sum_comm]
      have : ∀ d : ZMod p, ∑ y, F (y + a0 * d) = ∑ y, F y := fun d =>
        Fintype.sum_equiv (Equiv.addRight (a0 * d)) _ _ (fun y => rfl)
      simp [this, ZMod.card]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero, pow_one, zero_add, N]
    rw [h0]
    exact le_of_eq (by ring)
  | (m+1), F, a0, G, a, hG, ha => by
    have hP : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    obtain ⟨al, hal⟩ : ∃ al, al = a (Fin.last m) := ⟨_, rfl⟩
    have hne : a0 - al ≠ 0 := sub_ne_zero.mpr (hal ▸ (ha _).symm)
    obtain ⟨K, hKdef⟩ : ∃ K : ZMod p → ZMod p → ℝ, K = fun y d =>
        F (y + a0 * d) * ∏ i : Fin m, G i.castSucc (y + a i.castSucc * d) := ⟨_, rfl⟩
    have hL : ∑ y, ∑ d, F (y + a0 * d) * ∏ i, G i (y + a i * d) =
        ∑ y, ∑ d, G (Fin.last m) (y + al * d) * K y d := by
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun d _ => ?_
      rw [Fin.prod_univ_castSucc, hKdef, hal]; ring
    have hS := cs_step (G (Fin.last m)) (hG _) al K
    have hK : ∀ h y d, K y d * K (y - al * h) (d + h) =
        F (y + a0 * d) * F (y + a0 * d + (a0 - al) * h) *
          ∏ i : Fin m, (G i.castSucc (y + a i.castSucc * d) *
            G i.castSucc (y + a i.castSucc * d + (a i.castSucc - al) * h)) := by
      intro h y d
      rw [hKdef]
      simp only
      rw [Finset.prod_mul_distrib]
      have e0 : y - al * h + a0 * (d + h) = y + a0 * d + (a0 - al) * h := by ring
      have ei : ∀ i : Fin m, y - al * h + a i.castSucc * (d + h) =
          y + a i.castSucc * d + (a i.castSucc - al) * h := fun i => by ring
      simp only [e0, ei]
      ring
    have hIH : ∀ h, (p : ℝ) ^ (m + 1) * (∑ y, ∑ d, K y d * K (y - al * h) (d + h)) ^ (2 ^ m) ≤
        (p : ℝ) ^ (2 ^ (m + 1)) * N m (fun z => F z * F (z + (a0 - al) * h)) := by
      intro h
      have key := gvn m (fun z => F z * F (z + (a0 - al) * h)) a0
        (fun i z => G i.castSucc z * G i.castSucc (z + (a i.castSucc - al) * h))
        (fun i => a i.castSucc) (fun i x => by
          rw [abs_mul]; exact mul_le_one₀ (hG _ _) (abs_nonneg _) (hG _ _)) (fun i => ha _)
      refine le_trans (le_of_eq ?_) key
      congr 2
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun d _ => hK h y d
    have hN : ∑ h, N m (fun z => F z * F (z + (a0 - al) * h)) = N (m + 1) F := by
      rw [N]
      exact Fintype.sum_equiv (Equiv.mulLeft₀ (a0 - al) hne) _ _ (fun h => rfl)
    rw [hL]
    obtain ⟨L, hLdef⟩ : ∃ L, L = ∑ y, ∑ d, G (Fin.last m) (y + al * d) * K y d := ⟨_, rfl⟩
    obtain ⟨A, hAdef⟩ : ∃ A : ZMod p → ℝ, A = fun h =>
        ∑ y, ∑ d, K y d * K (y - al * h) (d + h) := ⟨_, rfl⟩
    have hpm := pmean (p : ℝ) (by simp [ZMod.card]) m A
    have hLS : L ^ 2 ≤ p * ∑ h, A h := by rw [hLdef, hAdef]; exact hS
    have hIH' : ∀ h, (p : ℝ) ^ (m + 1) * A h ^ (2 ^ m) ≤
        (p : ℝ) ^ (2 ^ (m + 1)) * N m (fun z => F z * F (z + (a0 - al) * h)) := by
      intro h; rw [hAdef]; exact hIH h
    rw [← hLdef, ← hN]
    calc (p : ℝ) ^ (m + 1 + 1) * L ^ (2 ^ (m + 1))
        = (p : ℝ) ^ (m + 1) * (p * (L ^ 2) ^ (2 ^ m)) := by
          rw [← pow_mul, pow_succ 2 m, mul_comm (2 ^ m) 2]; ring
      _ ≤ (p : ℝ) ^ (m + 1) * (p * (p * ∑ h, A h) ^ (2 ^ m)) := by gcongr
      _ = (p : ℝ) ^ (m + 1) * (p : ℝ) ^ (2 ^ m) * (p * (∑ h, A h) ^ (2 ^ m)) := by
          rw [mul_pow]; ring
      _ ≤ (p : ℝ) ^ (m + 1) * (p : ℝ) ^ (2 ^ m) * ((p : ℝ) ^ (2 ^ m) * ∑ h, A h ^ (2 ^ m)) := by
          gcongr
      _ = (p : ℝ) ^ (2 ^ (m + 1)) * ∑ h, (p : ℝ) ^ (m + 1) * A h ^ (2 ^ m) := by
          rw [← Finset.mul_sum, pow_succ 2 m, mul_two, pow_add]; ring
      _ ≤ (p : ℝ) ^ (2 ^ (m + 1)) * ∑ h, (p : ℝ) ^ (2 ^ (m + 1)) *
            N m (fun z => F z * F (z + (a0 - al) * h)) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hIH' h) (by positivity)
      _ = (p : ℝ) ^ (2 ^ (m + 1 + 1)) * ∑ h, N m (fun z => F z * F (z + (a0 - al) * h)) := by
          rw [← Finset.mul_sum, ← mul_assoc, ← pow_add]
          congr 2; ring


lemma gvnK {p : ℕ} [Fact p.Prime] (F g1 g2 g3 g4 g5 : ZMod p → ℝ) (a0 a1 a2 a3 a4 a5 : ZMod p)
    (h1 : ∀ x, |g1 x| ≤ 1) (h2 : ∀ x, |g2 x| ≤ 1) (h3 : ∀ x, |g3 x| ≤ 1) (h4 : ∀ x, |g4 x| ≤ 1) (h5 : ∀ x, |g5 x| ≤ 1)
    (n1 : a1 ≠ a0) (n2 : a2 ≠ a0) (n3 : a3 ≠ a0) (n4 : a4 ≠ a0) (n5 : a5 ≠ a0) :
    (p : ℝ) ^ 6 * (∑ y, ∑ d, F (y + a0 * d) *
      (g1 (y + a1 * d) * g2 (y + a2 * d) * g3 (y + a3 * d) * g4 (y + a4 * d) * g5 (y + a5 * d))) ^ 32 ≤ (p : ℝ) ^ 64 * N 5 F := by
  have := gvn 5 F a0 (fun i => if i.val = 0 then g1 else if i.val = 1 then g2 else if i.val = 2 then g3 else if i.val = 3 then g4 else g5)
    (fun i => if i.val = 0 then a1 else if i.val = 1 then a2 else if i.val = 2 then a3 else if i.val = 3 then a4 else a5)
    (by intro i x; fin_cases i <;> first | exact h1 x | exact h2 x | exact h3 x | exact h4 x | exact h5 x)
    (by intro i; fin_cases i <;> first | exact n1 | exact n2 | exact n3 | exact n4 | exact n5)
  simp only [Fin.prod_univ_five] at this
  exact this

lemma small (p c : ℕ) (hp : p ≤ 5) (hc : c < p) : ((c : ℝ) / p) ^ 5 * p < 2 := by
  interval_cases p <;> interval_cases c <;> norm_num

end OMA.GVN

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R3.H1 := by
  intro p _ E hE α f g1 g2 g3 g4 h2
  have hpr : p.Prime := Fact.out
  have hP : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
  have hα_def : α = (E.card : ℝ) / p := rfl
  have hcard : E.card ≤ p := by simpa [ZMod.card] using Finset.card_le_univ E
  have hα0 : 0 ≤ α := by rw [hα_def]; positivity
  have hα1 : α ≤ 1 := by rw [hα_def, div_le_one hP]; exact_mod_cast hcard
  have hαpos : 0 < α := by
    by_contra h
    have : α = 0 := le_antisymm (not_lt.mp h) hα0
    rw [this] at h2; norm_num at h2
  have hαp : α * p = E.card := by rw [hα_def]; field_simp
  have hEne : E ≠ Finset.univ := fun h => hE ⟨0, 1, one_ne_zero, fun i _ => by simp [h]⟩
  have hp3 : 5 < p := by
    by_contra hle
    have hlt : E.card < p := by
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hEne)
      simpa [ZMod.card] using this
    have := OMA.GVN.small p E.card (by omega) hlt
    rw [← hα_def] at this
    linarith
  have hc : ∀ i j : ℕ, i < 6 → j < 6 → i ≠ j → ((i : ℕ) : ZMod p) ≠ ((j : ℕ) : ZMod p) := by
    intro i j hi hj hij h
    rw [ZMod.natCast_eq_natCast_iff'] at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact hij h
  obtain ⟨ind, hind⟩ : ∃ ind : ZMod p → ℝ, ind = fun x => if x ∈ E then (1 : ℝ) else 0 := ⟨_, rfl⟩
  have hf : ∀ x, f x = ind x - α := fun x => by rw [hind]
  have hi01 : ∀ x, ind x = 0 ∨ ind x = 1 := fun x => by
    rw [hind]; by_cases h : x ∈ E <;> simp [h]
  have hib : ∀ x, |ind x| ≤ 1 := fun x => by
    rcases hi01 x with h | h <;> rw [h] <;> norm_num
  have hab : ∀ x : ZMod p, |(fun _ : ZMod p => α) x| ≤ 1 := fun x => by
    simp only; rw [abs_of_nonneg hα0]; exact hα1
  have t0 : (p : ℝ) ^ 6 * (∑ y : ZMod p, ∑ d : ZMod p, f (y + ((0 : ℕ) : ZMod p) * d) * (α * α * α * α * α)) ^ 32 ≤ (p : ℝ) ^ 64 * OMA.GVN.N 5 f :=
    OMA.GVN.gvnK f (fun _ => α) (fun _ => α) (fun _ => α) (fun _ => α) (fun _ => α) ((0 : ℕ) : ZMod p) ((1 : ℕ) : ZMod p) ((2 : ℕ) : ZMod p) ((3 : ℕ) : ZMod p) ((4 : ℕ) : ZMod p) ((5 : ℕ) : ZMod p) hab hab hab hab hab (hc 1 0 (by omega) (by omega) (by omega)) (hc 2 0 (by omega) (by omega) (by omega)) (hc 3 0 (by omega) (by omega) (by omega)) (hc 4 0 (by omega) (by omega) (by omega)) (hc 5 0 (by omega) (by omega) (by omega))
  have t1 : (p : ℝ) ^ 6 * (∑ y : ZMod p, ∑ d : ZMod p, f (y + ((1 : ℕ) : ZMod p) * d) * (ind (y + ((0 : ℕ) : ZMod p) * d) * α * α * α * α)) ^ 32 ≤ (p : ℝ) ^ 64 * OMA.GVN.N 5 f :=
    OMA.GVN.gvnK f ind (fun _ => α) (fun _ => α) (fun _ => α) (fun _ => α) ((1 : ℕ) : ZMod p) ((0 : ℕ) : ZMod p) ((2 : ℕ) : ZMod p) ((3 : ℕ) : ZMod p) ((4 : ℕ) : ZMod p) ((5 : ℕ) : ZMod p) hib hab hab hab hab (hc 0 1 (by omega) (by omega) (by omega)) (hc 2 1 (by omega) (by omega) (by omega)) (hc 3 1 (by omega) (by omega) (by omega)) (hc 4 1 (by omega) (by omega) (by omega)) (hc 5 1 (by omega) (by omega) (by omega))
  have t2 : (p : ℝ) ^ 6 * (∑ y : ZMod p, ∑ d : ZMod p, f (y + ((2 : ℕ) : ZMod p) * d) * (ind (y + ((0 : ℕ) : ZMod p) * d) * ind (y + ((1 : ℕ) : ZMod p) * d) * α * α * α)) ^ 32 ≤ (p : ℝ) ^ 64 * OMA.GVN.N 5 f :=
    OMA.GVN.gvnK f ind ind (fun _ => α) (fun _ => α) (fun _ => α) ((2 : ℕ) : ZMod p) ((0 : ℕ) : ZMod p) ((1 : ℕ) : ZMod p) ((3 : ℕ) : ZMod p) ((4 : ℕ) : ZMod p) ((5 : ℕ) : ZMod p) hib hib hab hab hab (hc 0 2 (by omega) (by omega) (by omega)) (hc 1 2 (by omega) (by omega) (by omega)) (hc 3 2 (by omega) (by omega) (by omega)) (hc 4 2 (by omega) (by omega) (by omega)) (hc 5 2 (by omega) (by omega) (by omega))
  have t3 : (p : ℝ) ^ 6 * (∑ y : ZMod p, ∑ d : ZMod p, f (y + ((3 : ℕ) : ZMod p) * d) * (ind (y + ((0 : ℕ) : ZMod p) * d) * ind (y + ((1 : ℕ) : ZMod p) * d) * ind (y + ((2 : ℕ) : ZMod p) * d) * α * α)) ^ 32 ≤ (p : ℝ) ^ 64 * OMA.GVN.N 5 f :=
    OMA.GVN.gvnK f ind ind ind (fun _ => α) (fun _ => α) ((3 : ℕ) : ZMod p) ((0 : ℕ) : ZMod p) ((1 : ℕ) : ZMod p) ((2 : ℕ) : ZMod p) ((4 : ℕ) : ZMod p) ((5 : ℕ) : ZMod p) hib hib hib hab hab (hc 0 3 (by omega) (by omega) (by omega)) (hc 1 3 (by omega) (by omega) (by omega)) (hc 2 3 (by omega) (by omega) (by omega)) (hc 4 3 (by omega) (by omega) (by omega)) (hc 5 3 (by omega) (by omega) (by omega))
  have t4 : (p : ℝ) ^ 6 * (∑ y : ZMod p, ∑ d : ZMod p, f (y + ((4 : ℕ) : ZMod p) * d) * (ind (y + ((0 : ℕ) : ZMod p) * d) * ind (y + ((1 : ℕ) : ZMod p) * d) * ind (y + ((2 : ℕ) : ZMod p) * d) * ind (y + ((3 : ℕ) : ZMod p) * d) * α)) ^ 32 ≤ (p : ℝ) ^ 64 * OMA.GVN.N 5 f :=
    OMA.GVN.gvnK f ind ind ind ind (fun _ => α) ((4 : ℕ) : ZMod p) ((0 : ℕ) : ZMod p) ((1 : ℕ) : ZMod p) ((2 : ℕ) : ZMod p) ((3 : ℕ) : ZMod p) ((5 : ℕ) : ZMod p) hib hib hib hib hab (hc 0 4 (by omega) (by omega) (by omega)) (hc 1 4 (by omega) (by omega) (by omega)) (hc 2 4 (by omega) (by omega) (by omega)) (hc 3 4 (by omega) (by omega) (by omega)) (hc 5 4 (by omega) (by omega) (by omega))
  have t5 : (p : ℝ) ^ 6 * (∑ y : ZMod p, ∑ d : ZMod p, f (y + ((5 : ℕ) : ZMod p) * d) * (ind (y + ((0 : ℕ) : ZMod p) * d) * ind (y + ((1 : ℕ) : ZMod p) * d) * ind (y + ((2 : ℕ) : ZMod p) * d) * ind (y + ((3 : ℕ) : ZMod p) * d) * ind (y + ((4 : ℕ) : ZMod p) * d))) ^ 32 ≤ (p : ℝ) ^ 64 * OMA.GVN.N 5 f :=
    OMA.GVN.gvnK f ind ind ind ind ind ((5 : ℕ) : ZMod p) ((0 : ℕ) : ZMod p) ((1 : ℕ) : ZMod p) ((2 : ℕ) : ZMod p) ((3 : ℕ) : ZMod p) ((4 : ℕ) : ZMod p) hib hib hib hib hib (hc 0 5 (by omega) (by omega) (by omega)) (hc 1 5 (by omega) (by omega) (by omega)) (hc 2 5 (by omega) (by omega) (by omega)) (hc 3 5 (by omega) (by omega) (by omega)) (hc 4 5 (by omega) (by omega) (by omega))
  have hC : ∑ y : ZMod p, ∑ d : ZMod p, ind (y + ((0 : ℕ) : ZMod p) * d) * ind (y + ((1 : ℕ) : ZMod p) * d) * ind (y + ((2 : ℕ) : ZMod p) * d) * ind (y + ((3 : ℕ) : ZMod p) * d) * ind (y + ((4 : ℕ) : ZMod p) * d) * ind (y + ((5 : ℕ) : ZMod p) * d) ≤ (E.card : ℝ) := by
    have hy : ∀ y : ZMod p, ∑ d : ZMod p, ind (y + ((0 : ℕ) : ZMod p) * d) * ind (y + ((1 : ℕ) : ZMod p) * d) * ind (y + ((2 : ℕ) : ZMod p) * d) * ind (y + ((3 : ℕ) : ZMod p) * d) * ind (y + ((4 : ℕ) : ZMod p) * d) * ind (y + ((5 : ℕ) : ZMod p) * d) ≤ ind y := by
      intro y
      calc _ ≤ ∑ d : ZMod p, (if d = 0 then ind y else 0) := by
            refine Finset.sum_le_sum fun d _ => ?_
            by_cases hd : d = 0
            · rw [if_pos hd, hd]
              simp only [mul_zero, add_zero]
              rcases hi01 y with h | h <;> rw [h] <;> norm_num
            · rw [if_neg hd]
              by_cases m0 : y + ((0 : ℕ) : ZMod p) * d ∈ E
              · by_cases m1 : y + ((1 : ℕ) : ZMod p) * d ∈ E
                · by_cases m2 : y + ((2 : ℕ) : ZMod p) * d ∈ E
                  · by_cases m3 : y + ((3 : ℕ) : ZMod p) * d ∈ E
                    · by_cases m4 : y + ((4 : ℕ) : ZMod p) * d ∈ E
                      · by_cases m5 : y + ((5 : ℕ) : ZMod p) * d ∈ E
                        · exfalso
                          refine hE ⟨y, d, hd, fun i hi => ?_⟩
                          interval_cases i
                          · exact m0
                          · exact m1
                          · exact m2
                          · exact m3
                          · exact m4
                          · exact m5
                        · have z : ind (y + ((5 : ℕ) : ZMod p) * d) = 0 := by rw [hind]; exact if_neg m5
                          simp only [z, mul_zero, zero_mul, le_refl]
                      · have z : ind (y + ((4 : ℕ) : ZMod p) * d) = 0 := by rw [hind]; exact if_neg m4
                        simp only [z, mul_zero, zero_mul, le_refl]
                    · have z : ind (y + ((3 : ℕ) : ZMod p) * d) = 0 := by rw [hind]; exact if_neg m3
                      simp only [z, mul_zero, zero_mul, le_refl]
                  · have z : ind (y + ((2 : ℕ) : ZMod p) * d) = 0 := by rw [hind]; exact if_neg m2
                    simp only [z, mul_zero, zero_mul, le_refl]
                · have z : ind (y + ((1 : ℕ) : ZMod p) * d) = 0 := by rw [hind]; exact if_neg m1
                  simp only [z, mul_zero, zero_mul, le_refl]
              · have z : ind (y + ((0 : ℕ) : ZMod p) * d) = 0 := by rw [hind]; exact if_neg m0
                simp only [z, mul_zero, zero_mul, le_refl]
        _ = ind y := by simp
    calc _ ≤ ∑ y : ZMod p, ind y := Finset.sum_le_sum fun y _ => hy y
      _ = E.card := by rw [hind]; simp
  have hid : (∑ y : ZMod p, ∑ d : ZMod p, f (y + ((0 : ℕ) : ZMod p) * d) * (α * α * α * α * α)) + (∑ y : ZMod p, ∑ d : ZMod p, f (y + ((1 : ℕ) : ZMod p) * d) * (ind (y + ((0 : ℕ) : ZMod p) * d) * α * α * α * α)) + (∑ y : ZMod p, ∑ d : ZMod p, f (y + ((2 : ℕ) : ZMod p) * d) * (ind (y + ((0 : ℕ) : ZMod p) * d) * ind (y + ((1 : ℕ) : ZMod p) * d) * α * α * α)) + (∑ y : ZMod p, ∑ d : ZMod p, f (y + ((3 : ℕ) : ZMod p) * d) * (ind (y + ((0 : ℕ) : ZMod p) * d) * ind (y + ((1 : ℕ) : ZMod p) * d) * ind (y + ((2 : ℕ) : ZMod p) * d) * α * α)) + (∑ y : ZMod p, ∑ d : ZMod p, f (y + ((4 : ℕ) : ZMod p) * d) * (ind (y + ((0 : ℕ) : ZMod p) * d) * ind (y + ((1 : ℕ) : ZMod p) * d) * ind (y + ((2 : ℕ) : ZMod p) * d) * ind (y + ((3 : ℕ) : ZMod p) * d) * α)) + (∑ y : ZMod p, ∑ d : ZMod p, f (y + ((5 : ℕ) : ZMod p) * d) * (ind (y + ((0 : ℕ) : ZMod p) * d) * ind (y + ((1 : ℕ) : ZMod p) * d) * ind (y + ((2 : ℕ) : ZMod p) * d) * ind (y + ((3 : ℕ) : ZMod p) * d) * ind (y + ((4 : ℕ) : ZMod p) * d))) + (p : ℝ) * ((p : ℝ) * α ^ 6) =
      ∑ y : ZMod p, ∑ d : ZMod p, ind (y + ((0 : ℕ) : ZMod p) * d) * ind (y + ((1 : ℕ) : ZMod p) * d) * ind (y + ((2 : ℕ) : ZMod p) * d) * ind (y + ((3 : ℕ) : ZMod p) * d) * ind (y + ((4 : ℕ) : ZMod p) * d) * ind (y + ((5 : ℕ) : ZMod p) * d) := by
    have hconst : (p : ℝ) * ((p : ℝ) * α ^ 6) = ∑ _y : ZMod p, ∑ _d : ZMod p, α ^ 6 := by
      simp [ZMod.card]
    rw [hconst]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [hf]
    ring
  obtain ⟨T0, hT0⟩ : ∃ T, T = ∑ y : ZMod p, ∑ d : ZMod p, f (y + ((0 : ℕ) : ZMod p) * d) * (α * α * α * α * α) := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ T, T = ∑ y : ZMod p, ∑ d : ZMod p, f (y + ((1 : ℕ) : ZMod p) * d) * (ind (y + ((0 : ℕ) : ZMod p) * d) * α * α * α * α) := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T, T = ∑ y : ZMod p, ∑ d : ZMod p, f (y + ((2 : ℕ) : ZMod p) * d) * (ind (y + ((0 : ℕ) : ZMod p) * d) * ind (y + ((1 : ℕ) : ZMod p) * d) * α * α * α) := ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ T, T = ∑ y : ZMod p, ∑ d : ZMod p, f (y + ((3 : ℕ) : ZMod p) * d) * (ind (y + ((0 : ℕ) : ZMod p) * d) * ind (y + ((1 : ℕ) : ZMod p) * d) * ind (y + ((2 : ℕ) : ZMod p) * d) * α * α) := ⟨_, rfl⟩
  obtain ⟨T4, hT4⟩ : ∃ T, T = ∑ y : ZMod p, ∑ d : ZMod p, f (y + ((4 : ℕ) : ZMod p) * d) * (ind (y + ((0 : ℕ) : ZMod p) * d) * ind (y + ((1 : ℕ) : ZMod p) * d) * ind (y + ((2 : ℕ) : ZMod p) * d) * ind (y + ((3 : ℕ) : ZMod p) * d) * α) := ⟨_, rfl⟩
  obtain ⟨T5, hT5⟩ : ∃ T, T = ∑ y : ZMod p, ∑ d : ZMod p, f (y + ((5 : ℕ) : ZMod p) * d) * (ind (y + ((0 : ℕ) : ZMod p) * d) * ind (y + ((1 : ℕ) : ZMod p) * d) * ind (y + ((2 : ℕ) : ZMod p) * d) * ind (y + ((3 : ℕ) : ZMod p) * d) * ind (y + ((4 : ℕ) : ZMod p) * d)) := ⟨_, rfl⟩
  rw [← hT0] at t0 hid
  rw [← hT1] at t1 hid
  rw [← hT2] at t2 hid
  rw [← hT3] at t3 hid
  rw [← hT4] at t4 hid
  rw [← hT5] at t5 hid
  have hsum : T0 + T1 + T2 + T3 + T4 + T5 + (p : ℝ) * ((p : ℝ) * α ^ 6) ≤ α * p := by
    rw [hid, hαp]; exact hC
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = α ^ 6 * (p : ℝ) ^ 2 / 12 := ⟨_, rfl⟩
  have hB : 0 < B := by rw [hBdef]; positivity
  have h4B : 6 * B ≤ -(T0 + T1 + T2 + T3 + T4 + T5) := by
    have : 0 ≤ α * p * (α ^ 5 * p - 2) :=
      mul_nonneg (mul_nonneg hα0 hP.le) (by linarith)
    rw [hBdef]; nlinarith
  have key : ∀ T : ℝ, B ≤ -T → (p : ℝ) ^ 6 * T ^ 32 ≤ (p : ℝ) ^ 64 * OMA.GVN.N 5 f →
      (p : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤ OMA.GVN.N 5 f := by
    intro T hT ht
    have h8 : B ^ 32 ≤ T ^ 32 := by
      have := pow_le_pow_left₀ hB.le hT 32
      rwa [Even.neg_pow (by decide : Even 32)] at this
    have : (p : ℝ) ^ 64 * ((p : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32) ≤ (p : ℝ) ^ 64 * OMA.GVN.N 5 f := by
      calc (p : ℝ) ^ 64 * ((p : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32) = (p : ℝ) ^ 6 * B ^ 32 := by
            rw [hBdef]; ring
        _ ≤ (p : ℝ) ^ 6 * T ^ 32 := by gcongr
        _ ≤ _ := ht
    exact le_of_mul_le_mul_left this (by positivity)
  have goal' : (p : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤ OMA.GVN.N 5 f := by
    by_cases q0 : B ≤ -T0
    · exact key T0 q0 t0
    by_cases q1 : B ≤ -T1
    · exact key T1 q1 t1
    by_cases q2 : B ≤ -T2
    · exact key T2 q2 t2
    by_cases q3 : B ≤ -T3
    · exact key T3 q3 t3
    by_cases q4 : B ≤ -T4
    · exact key T4 q4 t4
    by_cases q5 : B ≤ -T5
    · exact key T5 q5 t5
    linarith
  exact goal'
