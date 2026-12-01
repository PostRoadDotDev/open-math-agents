import OMAStatements.S_mo_420184
import Mathlib

namespace OMA.MO420184P

open OMA.S_mo_420184

set_option maxHeartbeats 0 in
theorem small : (F 0).card = 2 ∧ (F 1).card = 3 ∧ (F 2).card = 7 := by decide

set_option maxHeartbeats 0 in
theorem three : (F 3).card = 43 := by decide +kernel

end OMA.MO420184P

theorem OMA.solution : type_of% @OMA.S_mo_420184.main :=
  ⟨OMA.MO420184P.small.1, OMA.MO420184P.small.2.1, OMA.MO420184P.small.2.2, OMA.MO420184P.three⟩
