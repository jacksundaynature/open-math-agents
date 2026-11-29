import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R1_H2_R1
import Mathlib

namespace OMA.S18g
open Finset

theorem pars {p : ℕ} [Fact p.Prime] (G : ZMod p → ℝ) :
    ∑ r : ZMod p, ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * r)‖ ^ 2
      = p * ∑ x : ZMod p, G x ^ 2 := by
  have key : ∑ r : ZMod p, (∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * r)) *
      (starRingEnd ℂ) (∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * r))
      = (p : ℂ) * ∑ x : ZMod p, (G x : ℂ) ^ 2 := by
    simp_rw [map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, Finset.sum_mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    have h1 : ∀ y : ZMod p, ∑ r : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * r) *
        ((G y : ℂ) * ZMod.stdAddChar (-(y * r)))
        = (G x : ℂ) * (G y : ℂ) * (if x - y = 0 then (p : ℂ) else 0) := by
      intro y
      have h2 := AddChar.sum_mulShift (R := ZMod p) (R' := ℂ) (x - y)
        (ZMod.isPrimitive_stdAddChar p)
      rw [ZMod.card] at h2
      have h3 : (if x - y = 0 then (p : ℂ) else 0)
          = ∑ r : ZMod p, ZMod.stdAddChar (N := p) (r * (x - y)) := by
        rw [h2]; split_ifs <;> simp
      rw [h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have : r * (x - y) = x * r + -(y * r) := by ring
      rw [this, AddChar.map_add_eq_mul]; ring
    simp_rw [h1]
    rw [Finset.sum_eq_single x]
    · simp; ring
    · intro y _ hy
      have : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      simp [this]
    · simp
  have h4 : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h4] at key
  have := congrArg Complex.re key
  rw [← Complex.ofReal_sum] at this
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re] at this
  exact this

theorem afour {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (r : ZMod p) :
    ∑ a : ZMod p, ((∑ x : ZMod p, g x * g (x + a) : ℝ) : ℂ) * ZMod.stdAddChar (a * r)
      = ((‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * r)‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
  simp only [map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun a => ?_
  simp only [Equiv.coe_addLeft]
  have : a * r = -(x * r) + (x + a) * r := by ring
  rw [this, AddChar.map_add_eq_mul]; ring

theorem fourth {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ r : ZMod p, (‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * r)‖ ^ 2) ^ 2
      = p * ∑ a : ZMod p, (∑ x : ZMod p, g x * g (x + a)) ^ 2 := by
  have h1 := pars (fun a : ZMod p => ∑ x : ZMod p, g x * g (x + a))
  simp_rw [afour] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem sq_le_one {a : ℝ} (ha : |a| ≤ 1) : a ^ 2 ≤ 1 := by
  rw [abs_le] at ha; nlinarith [ha.1, ha.2]

theorem m1 {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb

/-- spectrum weight -/
noncomputable def W {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (h r : ZMod p) : ℝ :=
  ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * ZMod.stdAddChar (x * r)‖ ^ 2

noncomputable def A {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (h u : ZMod p) : ℝ :=
  ∑ x : ZMod p, (f x * f (x + h)) * (f (x + u) * f (x + u + h))

theorem W_nonneg {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (h r : ZMod p) : 0 ≤ W f h r := by
  unfold W; positivity

theorem L1 {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (h r : ZMod p) :
    ∑ u : ZMod p, (A f h u : ℂ) * ZMod.stdAddChar (u * r) = (W f h r : ℂ) := by
  have := afour (fun x => f x * f (x + h)) r
  simpa [A, W] using this

theorem sumW {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (h : ZMod p) :
    ∑ r : ZMod p, W f h r ≤ (p : ℝ) ^ 2 := by
  have h1 := pars (fun x => f x * f (x + h))
  have h2 : ∑ x : ZMod p, (f x * f (x + h)) ^ 2 ≤ p := by
    calc ∑ x : ZMod p, (f x * f (x + h)) ^ 2 ≤ ∑ x : ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => sq_le_one (m1 (hf _) (hf _))
      _ = p := by simp
  have h3 : ∑ r : ZMod p, W f h r = p * ∑ x : ZMod p, (f x * f (x + h)) ^ 2 := by
    simpa [W] using h1
  rw [h3, pow_two]
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  exact mul_le_mul_of_nonneg_left h2 hp

theorem W_le {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (h r : ZMod p) :
    W f h r ≤ (p : ℝ) ^ 2 :=
  le_trans (Finset.single_le_sum (fun s _ => W_nonneg f h s) (Finset.mem_univ r)) (sumW f hf h)

theorem A_abs_le {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (h u : ZMod p) :
    |A f h u| ≤ p := by
  unfold A
  calc |∑ x : ZMod p, (f x * f (x + h)) * (f (x + u) * f (x + u + h))|
      ≤ ∑ x : ZMod p, |(f x * f (x + h)) * (f (x + u) * f (x + u + h))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : ZMod p, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => m1 (m1 (hf _) (hf _)) (m1 (hf _) (hf _))
    _ = p := by simp

theorem sumW2 {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (h : ZMod p) :
    ∑ r : ZMod p, W f h r ^ 2 = p * ∑ u : ZMod p, A f h u ^ 2 := by
  have := fourth (fun x => f x * f (x + h))
  simpa [A, W] using this

theorem sumW2_le {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (h : ZMod p) :
    ∑ r : ZMod p, W f h r ^ 2 ≤ (p : ℝ) ^ 4 := by
  rw [sumW2]
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h1 : ∑ u : ZMod p, A f h u ^ 2 ≤ ∑ u : ZMod p, (p : ℝ) ^ 2 :=
    Finset.sum_le_sum fun u _ => by
      have := A_abs_le f hf h u
      rw [abs_le] at this
      nlinarith [this.1, this.2]
  have h2 : ∑ u : ZMod p, (p : ℝ) ^ 2 = (p : ℝ) ^ 3 := by
    simp; ring
  rw [h2] at h1
  calc (p : ℝ) * ∑ u : ZMod p, A f h u ^ 2 ≤ p * (p : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left h1 hp
    _ = (p : ℝ) ^ 4 := by ring

end OMA.S18g

namespace OMA.S18g
open Finset

theorem A_alt {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (h t : ZMod p) :
    A f h t = ∑ x : ZMod p, (f x * f (x + t)) * (f (x + h) * f (x + h + t)) := by
  unfold A
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [add_right_comm x t h]; ring

theorem A_shift {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (h h' t : ZMod p) :
    ∑ x : ZMod p, (f (x + h) * f (x + h + t)) * (f (x + h') * f (x + h' + t))
      = A f (h' - h) t := by
  unfold A
  refine Fintype.sum_equiv (Equiv.addRight h) _ _ fun x => ?_
  simp only [Equiv.coe_addRight]
  rw [show x + h + (h' - h) = x + h' by ring, show x + h + t + (h' - h) = x + h' + t by ring]
  ring

noncomputable def K {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (i : ZMod p × ZMod p) : ℝ :=
  f i.2 * f (i.2 + i.1)

noncomputable def V {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (u i : ZMod p × ZMod p) : ℂ :=
  ((f (i.2 + u.1) * f (i.2 + u.1 + i.1) : ℝ) : ℂ) * ZMod.stdAddChar (i.1 * u.2)

theorem stepA {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (u : ZMod p × ZMod p) :
    (W f u.1 u.2 : ℂ) = ∑ i : ZMod p × ZMod p, (K f i : ℂ) * V f u i := by
  rw [← L1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [A_alt, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [K, V]
  push_cast
  ring

theorem E1 {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (u u' : ZMod p × ZMod p) :
    ∑ i : ZMod p × ZMod p, V f u i * (starRingEnd ℂ) (V f u' i)
      = (W f (u'.1 - u.1) (u.2 - u'.2) : ℂ) := by
  rw [← L1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← A_shift f u.1 u'.1 t, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [V, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj]
  have : t * (u.2 - u'.2) = t * u.2 + -(t * u'.2) := by ring
  rw [this, AddChar.map_add_eq_mul]
  push_cast
  ring

theorem S_le {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (Γ : Finset (ZMod p × ZMod p)) :
    (∑ u ∈ Γ, W f u.1 u.2) ^ 2
      ≤ (p : ℝ) ^ 2 * ∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2) := by
  have stepB : ((∑ u ∈ Γ, W f u.1 u.2 : ℝ) : ℂ)
      = ∑ i : ZMod p × ZMod p, (K f i : ℂ) * ∑ u ∈ Γ, V f u i := by
    rw [Complex.ofReal_sum]
    simp_rw [stepA, Finset.mul_sum]
    rw [Finset.sum_comm]
  have stepC : (∑ u ∈ Γ, W f u.1 u.2) ^ 2
      ≤ (∑ i : ZMod p × ZMod p, K f i ^ 2) * ∑ i : ZMod p × ZMod p, ‖∑ u ∈ Γ, V f u i‖ ^ 2 := by
    have h1 : |∑ u ∈ Γ, W f u.1 u.2|
        ≤ ∑ i : ZMod p × ZMod p, |K f i| * ‖∑ u ∈ Γ, V f u i‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, stepB]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p × ZMod p))
      (fun i => |K f i|) (fun i => ‖∑ u ∈ Γ, V f u i‖)
    simp only [sq_abs] at h2
    calc (∑ u ∈ Γ, W f u.1 u.2) ^ 2 = |∑ u ∈ Γ, W f u.1 u.2| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ i : ZMod p × ZMod p, |K f i| * ‖∑ u ∈ Γ, V f u i‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ _ := h2
  have stepD : ∑ i : ZMod p × ZMod p, K f i ^ 2 ≤ (p : ℝ) ^ 2 := by
    calc ∑ i : ZMod p × ZMod p, K f i ^ 2 ≤ ∑ i : ZMod p × ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => sq_le_one (m1 (hf _) (hf _))
      _ = (p : ℝ) ^ 2 := by simp [pow_two]
  have stepE : ∑ i : ZMod p × ZMod p, ‖∑ u ∈ Γ, V f u i‖ ^ 2
      = ∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2) := by
    have h4 : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
      intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h5 : ((∑ i : ZMod p × ZMod p, ‖∑ u ∈ Γ, V f u i‖ ^ 2 : ℝ) : ℂ)
        = ((∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      simp_rw [h4, map_sum, Finset.sum_mul_sum]
      rw [Finset.sum_comm, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun u' _ => E1 f u u'
    exact_mod_cast h5
  calc (∑ u ∈ Γ, W f u.1 u.2) ^ 2
      ≤ (∑ i : ZMod p × ZMod p, K f i ^ 2) * ∑ i : ZMod p × ZMod p, ‖∑ u ∈ Γ, V f u i‖ ^ 2 := stepC
    _ ≤ (p : ℝ) ^ 2 * ∑ i : ZMod p × ZMod p, ‖∑ u ∈ Γ, V f u i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right stepD (Finset.sum_nonneg fun i _ => by positivity)
    _ = _ := by rw [stepE]

theorem sumW2_all {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∑ d : ZMod p × ZMod p, W f d.1 d.2 ^ 2 ≤ (p : ℝ) ^ 5 := by
  rw [Fintype.sum_prod_type]
  calc ∑ h : ZMod p, ∑ r : ZMod p, W f h r ^ 2 ≤ ∑ h : ZMod p, (p : ℝ) ^ 4 :=
        Finset.sum_le_sum fun h _ => sumW2_le f hf h
    _ = (p : ℝ) ^ 5 := by simp; ring

theorem energy {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (Γ : Finset (ZMod p × ZMod p)) :
    (∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2)) ^ 2
      ≤ (p : ℝ) ^ 5 * ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
          (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
  classical
  set s : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) := Γ ×ˢ Γ with hs
  set φ : (ZMod p × ZMod p) × (ZMod p × ZMod p) → ZMod p × ZMod p :=
    fun P => (P.2.1 - P.1.1, P.1.2 - P.2.2) with hφ
  set N : ZMod p × ZMod p → ℕ := fun b => (s.filter (fun P => φ P = b)).card with hN
  have hT : ∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2)
      = ∑ b ∈ s.image φ, (N b : ℝ) * W f b.1 b.2 := by
    rw [← Finset.sum_product', ← hs]
    have := Finset.sum_comp (s := s) (fun b : ZMod p × ZMod p => W f b.1 b.2) φ
    simp only [nsmul_eq_mul] at this
    exact this
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (s.image φ) (fun b => (N b : ℝ))
    (fun b => W f b.1 b.2)
  have hW : ∑ b ∈ s.image φ, W f b.1 b.2 ^ 2 ≤ (p : ℝ) ^ 5 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun b _ _ => by positivity)) (sumW2_all f hf)
  have hNN : ∑ b ∈ s.image φ, (N b : ℝ) ^ 2
      = (((s ×ˢ s).filter (fun q => φ q.2 = φ q.1)).card : ℝ) := by
    have h1 := Finset.sum_comp (s := s) (fun b : ZMod p × ZMod p => (N b : ℝ)) φ
    simp only [nsmul_eq_mul] at h1
    have h2 : ∑ b ∈ s.image φ, (N b : ℝ) ^ 2 = ∑ P ∈ s, (N (φ P) : ℝ) := by
      rw [h1]
      exact Finset.sum_congr rfl fun b _ => by rw [pow_two]
    have hnat : ((s ×ˢ s).filter (fun q => φ q.2 = φ q.1)).card = ∑ P ∈ s, N (φ P) := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp only [hN]
      rw [Finset.card_filter]
    rw [h2, hnat]
    push_cast
    rfl
  have hQ : ((s ×ˢ s).filter (fun q => φ q.2 = φ q.1)).card
      ≤ (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
    refine Finset.card_le_card_of_injOn (fun q => ((q.1.2, q.2.1), (q.1.1, q.2.2))) ?_ ?_
    · intro q hq
      simp only [Finset.coe_filter, Finset.mem_product, hs, hφ,
        Prod.mk.injEq] at hq ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hq
      refine ⟨⟨⟨h2, h3⟩, h1, h4⟩, ?_⟩
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add]; linear_combination -h5
      · simp only [Prod.snd_add]; linear_combination h6
    · intro q _ q' _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      exact Prod.ext (Prod.ext h3 h1) (Prod.ext h2 h4)
  rw [hT]
  have hp5 : (0 : ℝ) ≤ (p : ℝ) ^ 5 := by positivity
  calc (∑ b ∈ s.image φ, (N b : ℝ) * W f b.1 b.2) ^ 2
      ≤ (∑ b ∈ s.image φ, (N b : ℝ) ^ 2) * ∑ b ∈ s.image φ, W f b.1 b.2 ^ 2 := hCS
    _ ≤ (((s ×ˢ s).filter (fun q => φ q.2 = φ q.1)).card : ℝ) * (p : ℝ) ^ 5 := by
        rw [hNN]
        exact mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)
    _ ≤ ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
          * (p : ℝ) ^ 5 := by
        have : (((s ×ˢ s).filter (fun q => φ q.2 = φ q.1)).card : ℝ)
            ≤ ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
              (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by exact_mod_cast hQ
        exact mul_le_mul_of_nonneg_right this hp5
    _ = _ := by ring

end OMA.S18g

namespace OMA.S18g
open Finset

theorem expform {p : ℕ} [Fact p.Prime] (j : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℕ) : ℂ) / (p : ℂ)) = ZMod.stdAddChar j := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

theorem single_valued {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (η : ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hη : 0 < η)
    (hU : η * (p : ℝ) ^ 3 ≤ ∑ h : ZMod p, W f h (ξ h))
    (H₀ : Finset (ZMod p))
    (hH : ∀ h : ZMod p, h ∈ H₀ ↔ (η / 2) * (p : ℝ) ^ 2 ≤ W f h (ξ h)) :
    (η / 2) * (p : ℝ) ≤ (H₀.card : ℝ) ∧
    (η ^ 4 / 16) * (p : ℝ) ^ 3 ≤
      ((((H₀ ×ˢ H₀) ×ˢ (H₀ ×ˢ H₀)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
          ξ q.1.1 + ξ q.1.2 = ξ q.2.1 + ξ q.2.2)).card : ℝ) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hc : 0 < (η / 2) * (p : ℝ) ^ 2 := by positivity
  have hsplit : ∑ h : ZMod p, W f h (ξ h)
      = ∑ h ∈ H₀, W f h (ξ h)
        + ∑ h ∈ (univ : Finset (ZMod p)).filter (fun h => h ∉ H₀), W f h (ξ h) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun h => h ∈ H₀)]
    congr 1
    exact Finset.sum_congr (by ext d; simp) fun _ _ => rfl
  have hsmall : ∑ h ∈ (univ : Finset (ZMod p)).filter (fun h => h ∉ H₀), W f h (ξ h)
      ≤ (η / 2) * (p : ℝ) ^ 3 := by
    calc ∑ h ∈ (univ : Finset (ZMod p)).filter (fun h => h ∉ H₀), W f h (ξ h)
        ≤ ∑ h ∈ (univ : Finset (ZMod p)).filter (fun h => h ∉ H₀), (η / 2) * (p : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hd' : ¬ (η / 2) * (p : ℝ) ^ 2 ≤ W f h (ξ h) :=
            fun hh' => (Finset.mem_filter.mp hh).2 ((hH h).mpr hh')
          exact le_of_lt (not_le.mp hd')
      _ ≤ ∑ h : ZMod p, (η / 2) * (p : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hc.le)
      _ = (η / 2) * (p : ℝ) ^ 3 := by simp; ring
  have hS : (η / 2) * (p : ℝ) ^ 3 ≤ ∑ h ∈ H₀, W f h (ξ h) := by linarith
  refine ⟨?_, ?_⟩
  · have h1 : ∑ h ∈ H₀, W f h (ξ h) ≤ (H₀.card : ℝ) * (p : ℝ) ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun d _ => W_le f hf _ _
    have h2 : ((η / 2) * (p : ℝ)) * (p : ℝ) ^ 2 ≤ (H₀.card : ℝ) * (p : ℝ) ^ 2 := by
      calc ((η / 2) * (p : ℝ)) * (p : ℝ) ^ 2 = (η / 2) * (p : ℝ) ^ 3 := by ring
        _ ≤ _ := le_trans hS h1
    exact le_of_mul_le_mul_right h2 hp2
  · set Γ : Finset (ZMod p × ZMod p) := H₀.image (fun h => (h, ξ h)) with hΓ
    have hSΓ : ∑ d ∈ Γ, W f d.1 d.2 = ∑ h ∈ H₀, W f h (ξ h) := by
      rw [hΓ, Finset.sum_image]
      intro a _ b _ hab
      exact (Prod.mk.inj hab).1
    have hS' : (η / 2) * (p : ℝ) ^ 3 ≤ ∑ d ∈ Γ, W f d.1 d.2 := by rw [hSΓ]; exact hS
    have hT0 : 0 ≤ ∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun u' _ => W_nonneg f _ _
    have hSle := S_le f hf Γ
    have hen := energy f hf Γ
    have hQ : (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card
        ≤ (((H₀ ×ˢ H₀) ×ˢ (H₀ ×ˢ H₀)).filter
          (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
            ξ q.1.1 + ξ q.1.2 = ξ q.2.1 + ξ q.2.2)).card := by
      have hmem : ∀ u ∈ Γ, u.1 ∈ H₀ ∧ u.2 = ξ u.1 := by
        intro u hu
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hu
        exact ⟨hh, rfl⟩
      refine Finset.card_le_card_of_injOn
        (fun q => ((q.1.1.1, q.1.2.1), (q.2.1.1, q.2.2.1))) ?_ ?_
      · intro q hq
        have hq0 := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
        simp only [Finset.mem_product] at hq0
        obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hq0
        have a1 := hmem _ h1
        have a2 := hmem _ h2
        have a3 := hmem _ h3
        have a4 := hmem _ h4
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩)
        · simp only [Finset.mem_product]
          exact ⟨⟨a1.1, a2.1⟩, a3.1, a4.1⟩
        · exact congrArg Prod.fst h5
        · have := congrArg Prod.snd h5
          simp only [Prod.snd_add] at this
          rw [a1.2, a2.2, a3.2, a4.2] at this
          exact this
      · intro q hq q' hq' h
        have hq0 := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
        have hq0' := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
        simp only [Finset.mem_product] at hq0 hq0'
        obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hq0
        obtain ⟨⟨⟨h1', h2'⟩, h3', h4'⟩, -⟩ := hq0'
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨e1, e2⟩, e3, e4⟩ := h
        have ext2 : ∀ u ∈ Γ, ∀ u' ∈ Γ, u.1 = u'.1 → u = u' := by
          intro u hu u' hu' he
          refine Prod.ext he ?_
          rw [(hmem u hu).2, (hmem u' hu').2, he]
        exact Prod.ext (Prod.ext (ext2 _ h1 _ h1' e1) (ext2 _ h2 _ h2' e2))
          (Prod.ext (ext2 _ h3 _ h3' e3) (ext2 _ h4 _ h4' e4))
    have hc3 : 0 ≤ (η / 2) * (p : ℝ) ^ 3 := by positivity
    have h1 : ((η / 2) * (p : ℝ) ^ 3) ^ 2 ≤ (∑ d ∈ Γ, W f d.1 d.2) ^ 2 :=
      pow_le_pow_left₀ hc3 hS' 2
    have h2 : ((η / 2) * (p : ℝ) ^ 3) ^ 2
        ≤ (p : ℝ) ^ 2 * ∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2) := le_trans h1 hSle
    have h3 : (η / 2) ^ 2 * (p : ℝ) ^ 4 ≤ ∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2) := by
      have : (p : ℝ) ^ 2 * ((η / 2) ^ 2 * (p : ℝ) ^ 4)
          ≤ (p : ℝ) ^ 2 * ∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2) := by
        calc (p : ℝ) ^ 2 * ((η / 2) ^ 2 * (p : ℝ) ^ 4) = ((η / 2) * (p : ℝ) ^ 3) ^ 2 := by ring
          _ ≤ _ := h2
      exact le_of_mul_le_mul_left this hp2
    have hc4 : 0 ≤ (η / 2) ^ 2 * (p : ℝ) ^ 4 := by positivity
    have h4 : ((η / 2) ^ 2 * (p : ℝ) ^ 4) ^ 2
        ≤ (∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2)) ^ 2 := pow_le_pow_left₀ hc4 h3 2
    have h5 := le_trans h4 hen
    have hp5 : (0 : ℝ) < (p : ℝ) ^ 5 := by positivity
    have hQ' : ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
        ≤ ((((H₀ ×ˢ H₀) ×ˢ (H₀ ×ˢ H₀)).filter
          (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
            ξ q.1.1 + ξ q.1.2 = ξ q.2.1 + ξ q.2.2)).card : ℝ) := by exact_mod_cast hQ
    have h6 : (p : ℝ) ^ 5 * ((η ^ 4 / 16) * (p : ℝ) ^ 3)
        ≤ (p : ℝ) ^ 5 * ((((H₀ ×ˢ H₀) ×ˢ (H₀ ×ˢ H₀)).filter
          (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
            ξ q.1.1 + ξ q.1.2 = ξ q.2.1 + ξ q.2.2)).card : ℝ) := by
      calc (p : ℝ) ^ 5 * ((η ^ 4 / 16) * (p : ℝ) ^ 3) = ((η / 2) ^ 2 * (p : ℝ) ^ 4) ^ 2 := by ring
        _ ≤ _ := h5
        _ ≤ _ := mul_le_mul_of_nonneg_left hQ' hp5.le
    exact le_of_mul_le_mul_left h6 hp5

end OMA.S18g

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R1_H2_R1.H2 := by
  classical
  intro p _ f ξ η hf hη hU
  simp_rw [OMA.S18g.expform] at hU
  obtain ⟨h2, h3⟩ := OMA.S18g.single_valued f ξ η hf hη hU
    ((Finset.univ : Finset (ZMod p)).filter
      (fun h => (η / 2) * (p : ℝ) ^ 2 ≤ OMA.S18g.W f h (ξ h)))
    (fun u => by simp)
  refine ⟨_, ?_, h2, ?_⟩
  · intro u hu
    simp_rw [OMA.S18g.expform]
    exact (Finset.mem_filter.mp hu).2
  · convert h3
