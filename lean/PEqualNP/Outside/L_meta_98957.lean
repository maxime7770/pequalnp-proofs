import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98957

def circuit98957 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩,
⟨.and, [0, 3]⟩,
⟨.or, [0, 3]⟩,
⟨.and, [3, 4]⟩,
⟨.and, [4, 5]⟩,
⟨.or, [1, 8]⟩,
⟨.or, [2, 9]⟩,
⟨.or, [7, 9]⟩,
⟨.or, [2, 10]⟩,
⟨.and, [10, 11]⟩,
⟨.and, [12, 13]⟩,
⟨.or, [6, 14]⟩,
⟨.not, [16]⟩], 17⟩

end PEqualNP.Outside.L_meta_98957

open PEqualNP.Outside.L_meta_98957

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem PEqualNP.Outside.L_meta_98957 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k) ∧ ∃ i j : ℕ, i < 5 + C.size ∧ j < 5 + C.size ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD i false = (87495999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD j false = (4294507688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨circuit98957, ?_, by decide, ?_, 17, 15, by decide, by decide, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit98957]
  · intro k g hg a ha
    have hk := (List.getElem?_eq_some_iff.mp hg).1
    change k < 13 at hk
    interval_cases k <;> simp [circuit98957] at hg <;> subst g <;> simp_all <;> omega
  · decide +kernel
  · decide +kernel
