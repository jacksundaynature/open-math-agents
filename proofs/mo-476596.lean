import OMAStatements.S_mo_476596
import Mathlib
open Computable
theorem OMA.solution : type_of% @OMA.S_mo_476596.main := by
  let e : ℚ → ℕ := @Encodable.encode ℚ Primcodable.toEncodable
  have he : Computable e := Computable.encode
  have hs (n) : e (Denumerable.ofNat ℚ n) = n := Denumerable.encode_ofNat n
  refine ⟨e, he, fun n => ⟨_, hs n⟩, fun f hf => ⟨_, hf.comp ((he.comp fst).pair ((he.comp (fst.comp snd)).pair ((he.comp (fst.comp (snd.comp snd))).pair (he.comp (snd.comp (snd.comp snd)))))), fun _ _ _ _ => rfl, fun h x => ?_, fun h x => ?_⟩⟩
  · obtain ⟨y, hy⟩ := h (e x)
    exact ⟨Denumerable.ofNat ℚ y, fun z => let ⟨w, hw⟩ := hy (e z); ⟨Denumerable.ofNat ℚ w, by rwa [hs, hs]⟩⟩
  obtain ⟨y, hy⟩ := h (Denumerable.ofNat ℚ x)
  exact ⟨e y, fun z => let ⟨w, hw⟩ := hy (Denumerable.ofNat ℚ z); ⟨e w, by rwa [hs, hs] at hw⟩⟩
