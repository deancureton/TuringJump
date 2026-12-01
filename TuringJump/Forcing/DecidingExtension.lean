module

public import TuringJump.Forcing.ArithmeticSelector
public import TuringJump.Forcing.PiTwoDecision

/-! # Realized deciding extensions preserving the coding real

This file constructs actual finite functionals and finite lists of total
protection programs. The uniform stage runtime is not part of this finite-extension construction.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

/-- Interpret ordinary finite state data. -/
noncomputable def codedCondition (D : Set Nat) (s : Nat × List Nat) : Condition :=
  ⟨FiniteFunctional.functionalOfNat s.1,s.2.map (programReal D)⟩

/-- Validity only concerns the actual stored programs and excluded coding real. -/
def CodedStateValid (A D : Set Nat) (s : Nat × List Nat) : Prop :=
  ProgramsTotal D s.2 ∧ characteristicReal A ∉ s.2.map (programReal D)

theorem programsTotal_append {D : Set Nat} {l m : List Nat}
    (hl : ProgramsTotal D l) (hm : ProgramsTotal D m) : ProgramsTotal D (l ++ m) := by
  intro r hr n
  rcases List.mem_append.mp hr with hr | hr
  · exact hl r hr n
  · exact hm r hr n

/-- The existence part of the source deciding-extension construction, including
realized total protection indices and the no-new-A-computations guarantee. -/
theorem exists_deciding_extension (A B : Set Nat)
    (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (hb : ComputableIn {oracle B} body) (hnot : ¬ SetReducible A (setJump B))
    (f : Nat) (codes : List Nat) (z : Nat)
    (hv : CodedStateValid A (setJump (setJump B)) (f,codes)) :
    ∃ g nextCodes,
      CodedStateValid A (setJump (setJump B)) (g,nextCodes) ∧
      codedCondition (setJump (setJump B)) (g,nextCodes) ≤
        codedCondition (setJump (setJump B)) (f,codes) ∧
      (∀ a ∈ (FiniteFunctional.functionalOfNat g).axioms,
        InitialSegment a.use (characteristicReal A) →
          a ∈ (FiniteFunctional.functionalOfNat f).axioms) ∧
      (ForcesPiTwo (codedCondition (setJump (setJump B)) (g,nextCodes))
          (fun m n => (body (z,(m,n))).asFormula) ∨
        ∃ m, ForcesPiOne (codedCondition (setJump (setJump B)) (g,nextCodes))
          (fun n => .neg (body (z,(m,n))).asFormula)) := by
  classical
  let D := setJump (setJump B)
  let L := codes.map (programReal D)
  by_cases hp : InfAbove (testedListTree (α := List Bool) (PiTwoTree.reject body)
      (Encodable.encode (f,z,codes.length + 1))) []
  · have hex := (PiTwoTree.infAbove_nil_iff body f z (codes.length+1)).mp hp
    obtain ⟨output,_,hs⟩ := exists_piTwo_protection_selector A B body hb hnot
    obtain ⟨new,_,_,ht,hn,hforce⟩ := hs f z (codes.length+1) hex
    refine ⟨f,codes ++ new,⟨programsTotal_append hv.1 ht,?_⟩,?_,?_,Or.inl ?_⟩
    · simpa only [List.map_append,List.mem_append,not_or] using And.intro hv.2 hn
    · simpa only [codedCondition,Condition.protect,List.map_append,D] using
        Condition.protect_le (codedCondition D (f,codes)) (new.map (programReal D))
    · intro a ha _
      exact ha
    · apply hforce.mono
      apply Condition.same_functional_le
      · rfl
      · intro X hX
        simpa only [codedCondition,List.map_append] using List.mem_append_right L hX
  · have hlen : (L ++ [characteristicReal A]).length = codes.length + 1 := by simp [L]
    have hn : ¬ InfAbove (testedListTree (α := List Bool) (PiTwoTree.reject body)
        (Encodable.encode (f,z,(L ++ [characteristicReal A]).length))) [] := by simpa [hlen] using hp
    obtain ⟨g,m,k,he,hi⟩ := PiTwoDecision.exists_counter_of_not_infAbove body f z
      (L ++ [characteristicReal A]) hn
    have hex := (PiTwoTree.mem_lowerInf_iff body g z m k).mp hi
    have hex' : ∃ K : List Real, K.length = k ∧
        ForcesPiOne ⟨FiniteFunctional.functionalOfNat g,K⟩
          (fun n => (PiTwoTree.counterBody body (Nat.pair z m,n)).asFormula) := by
      obtain ⟨K,hlen,hf⟩ := hex
      exact ⟨K,hlen,(PiTwoTree.forces_counterBody_iff body _ z m).mpr hf⟩
    obtain ⟨output,_,hs⟩ := exists_piOne_protection_selector A B
      (PiTwoTree.counterBody body) (PiTwoTree.computableIn_counterBody hb) hnot
    obtain ⟨new,_,_,ht,hn,hforce⟩ := hs g (Nat.pair z m) k hex'
    refine ⟨g,codes ++ new,⟨programsTotal_append hv.1 ht,?_⟩,?_,?_,Or.inr ⟨m,?_⟩⟩
    · simpa only [List.map_append,List.mem_append,not_or] using And.intro hv.2 hn
    · refine ⟨he.inclusion,he.longer,?_,?_⟩
      · intro X hX
        simpa only [codedCondition,List.map_append] using
          List.mem_append_left (new.map (programReal D)) hX
      · intro a ha hna X hX
        exact he.avoids a ha hna X (List.mem_append_left _ hX)
    · intro a ha huse
      exact Condition.applicable_mem he (by simp) ha huse
    · apply ((PiTwoTree.forces_counterBody_iff body _ z m).mp hforce).mono
      apply Condition.same_functional_le
      · rfl
      · intro X hX
        simpa only [codedCondition,List.map_append] using List.mem_append_right L hX

end TuringJump.Forcing
