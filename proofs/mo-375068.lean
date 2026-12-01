import OMAStatements.S_mo_375068
import Mathlib

namespace OMA.MO375068P

open OMA.S_mo_375068

theorem solved : ∀ (C : ∀ α : Type, TopologicalSpace α → Prop) (X X' : Type)
    [TopologicalSpace X] [TopologicalSpace X'], IsStable C X → IsStable C X' →
    Nonempty (X ≃ₜ X') := by
  intro C X X' _ _ hX hX'
  obtain ⟨hCX, hXabs⟩ := hX
  obtain ⟨hCX', hX'abs⟩ := hX'
  obtain ⟨e1⟩ := hXabs X' inferInstance hCX'
  obtain ⟨e2⟩ := hX'abs X inferInstance hCX
  exact ⟨e1.symm.trans ((Homeomorph.prodComm X X').trans e2)⟩

end OMA.MO375068P

theorem OMA.solution : type_of% @OMA.S_mo_375068.main := OMA.MO375068P.solved
