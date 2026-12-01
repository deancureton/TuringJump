module

public import TuringJump.Forcing.DecidingExtension
public import TuringJump.Forcing.CodingShape

/-! # Concrete initial state and coding-domain invariants -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

abbrev StageState := Nat × List Nat

def initialState : StageState := (Encodable.encode ([] : List Axiom),[])

def readState (code : Nat) : StageState := (Encodable.decode code).getD initialState

theorem primrec_readState : Primrec readState :=
  Primrec.option_getD.comp Primrec.decode (.const initialState)

@[simp] theorem readState_encode (s : StageState) : readState (Encodable.encode s) = s := by
  simp only [readState,Encodable.encodek,Option.getD_some]

/-- Exactly the first n inputs have been coded on A. -/
def CodingDomain (A : Set Nat) (s : StageState) (n : Nat) : Prop :=
  ∀ m, (∃ v, (FiniteFunctional.functionalOfNat s.1).Evaluates (characteristicReal A) m v) ↔ m < n

def StageValid (A D : Set Nat) (n : Nat) (s : StageState) : Prop :=
  CodedStateValid A D s ∧ CodingDomain A s n

theorem initialState_valid (A D : Set Nat) : StageValid A D 0 initialState := by
  have hv : FiniteFunctional.ValidList ([] : List Axiom) := by
    simp [FiniteFunctional.ValidList]
  have hF : FiniteFunctional.functionalOfNat (Encodable.encode ([] : List Axiom)) =
      FiniteFunctional.empty := by
    rw [FiniteFunctional.functionalOfNat_encode _ hv]
    rfl
  constructor
  · constructor
    · intro r hr
      simp [initialState] at hr
    · simp [initialState]
  · intro m
    change (∃ v, (FiniteFunctional.functionalOfNat (Encodable.encode ([] : List Axiom))).Evaluates
      (characteristicReal A) m v) ↔ m < 0
    rw [hF]
    simp [FiniteFunctional.Evaluates,FiniteFunctional.empty]

/-- The deciding step's literal no-new-A-axioms guarantee preserves all coding values. -/
theorem evaluates_iff_of_no_new_applicable {A : Set Nat} {F G : FiniteFunctional}
    (hi : F.axioms ⊆ G.axioms)
    (hn : ∀ a ∈ G.axioms, InitialSegment a.use (characteristicReal A) → a ∈ F.axioms)
    (n : Nat) (v : Bool) :
    G.Evaluates (characteristicReal A) n v ↔ F.Evaluates (characteristicReal A) n v := by
  constructor
  · rintro ⟨a,ha,hin,hv,huse⟩
    exact ⟨a,hn a ha huse,hin,hv,huse⟩
  · exact FiniteFunctional.evaluates_mono hi

/-- The actual deciding extension retains the exact finite coding domain. -/
theorem codingDomain_of_no_new_applicable {A D : Set Nat} {s t : StageState} {n : Nat}
    (hdom : CodingDomain A s n) (hle : codedCondition D t ≤ codedCondition D s)
    (hn : ∀ a ∈ (FiniteFunctional.functionalOfNat t.1).axioms,
      InitialSegment a.use (characteristicReal A) → a ∈ (FiniteFunctional.functionalOfNat s.1).axioms) :
    CodingDomain A t n := by
  intro m
  rw [← hdom m]
  apply exists_congr
  intro v
  exact evaluates_iff_of_no_new_applicable hle.inclusion hn m v

/-- The literal append algorithm codes the current stage number, then grows
its domain by exactly one. -/
theorem codingDomain_after_extend (A : Set Nat) (L : List Real) (f q n : Nat) (bit : Bool)
    (hq : q ∈ CodingExtension.extend A L (f,bit))
    (hdom : CodingDomain A (f,[]) n) :
    CodingDomain A (q,[]) (n+1) ∧
      (FiniteFunctional.functionalOfNat q).Evaluates (characteristicReal A) n bit := by
  have hn := (CodingExtension.coding_extend_domain A L (f,bit) q n hq hdom).1
  have hnext := (CodingExtension.coding_extend_domain A L (f,bit) q n hq hdom).2
  obtain ⟨k,hk,heval⟩ := CodingExtension.coding_extend_evaluates_iff A L (f,bit) q hq
  have heq : k = n := Part.mem_unique hk hn
  subst k
  exact ⟨hnext,(heval n bit).mpr (Or.inr ⟨rfl,rfl⟩)⟩

end TuringJump.Forcing
