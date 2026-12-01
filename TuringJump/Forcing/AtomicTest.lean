module

public import TuringJump.Forcing.AtomicExtension
public import TuringJump.Forcing.ProtectedOracle

/-! # Actual finite atomic tests

Natural axiom codes use the canonical `decode₂`, matching `functionalCode`. The negative test uses the realized
finite obstruction criterion, with the corrected non-strict length obstruction.
Only finite protected-prefix queries are needed; no forcing decision oracle is
assumed. This file does not define general forcing semantics.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing


namespace AtomicTest

def decodedAtom (n : Nat) : Axiom :=
  (Encodable.decode₂ Axiom n).getD ⟨0,false,[]⟩

private theorem primrec_decodedAtom : Primrec decodedAtom :=
  Primrec.option_getD.comp Primrec.decode₂ (.const _)

def atomValid (n : Nat) : Bool := (Encodable.decode₂ Axiom n).isSome

private theorem primrec_atomValid : Primrec atomValid :=
  Primrec.option_isSome.comp Primrec.decode₂

def memberTest (p : Nat × Axiom) : Bool :=
  decide (p.2 ∈ FiniteFunctional.enumerationList p.1)

private theorem primrec_memberTest : Primrec memberTest := by
  have hm : PrimrecRel (fun (a : Axiom) (l : List Axiom) => a ∈ l) :=
    Primrec.eq.exists_mem_list.swap.of_eq (by intro p; simp)
  exact (hm.comp .snd (FiniteFunctional.primrec_enumerationList.comp .fst)).decide


end AtomicTest

open AtomicTest

/-- Invalid axiom decodes return false. The first coordinate indexes the actual
surjective enumeration of finite functionals. -/
def positiveMembershipTest (p : Nat × Nat) : Bool :=
  atomValid p.2 && memberTest (p.1, decodedAtom p.2)

theorem primrec_positiveMembershipTest : Primrec positiveMembershipTest :=
  Primrec.and.comp (primrec_atomValid.comp .snd)
    (primrec_memberTest.comp (Primrec.fst.pair (primrec_decodedAtom.comp .snd)))

@[simp] theorem positiveMembershipTest_eq_true_iff (p : Nat × Nat) :
    positiveMembershipTest p = true ↔ ∃ a,
      Encodable.decode₂ Axiom p.2 = some a ∧
      a ∈ (FiniteFunctional.functionalOfNat p.1).axioms := by
  cases h : Encodable.decode₂ Axiom p.2 <;>
    simp [positiveMembershipTest, atomValid, decodedAtom, memberTest, h]


/-- A set of prefixes, forgetting tuple order and repetitions. -/
def protectedPrefixSet (L : List Real) (k : Nat) : Set BinaryString :=
  {σ | ∃ X ∈ L, realPrefix X k = σ}


/-- A use of length at most `k` is protected exactly when it prefixes one of
these length-`k` strings. This also holds for zero length and empty tuples. -/
theorem exists_protected_initialSegment_iff (L : List Real) (σ : BinaryString)
    (k : Nat) (hk : σ.length ≤ k) :
    (∃ X ∈ L, InitialSegment σ X) ↔
      ∃ τ ∈ protectedPrefixSet L k, σ <+: τ := by
  constructor
  · rintro ⟨X,hX,hσ⟩
    exact ⟨realPrefix X k, ⟨X,hX,rfl⟩, hσ.prefix_realPrefix hk⟩
  · rintro ⟨τ,⟨X,hX,rfl⟩,hp⟩
    exact ⟨X,hX,(realPrefix_initialSegment X k).of_prefix hp⟩


/-- A primitive recursive sufficient prefix bound; invalid codes use zero. -/
def atomicPrefixBound (n : Nat) : Nat := (decodedAtom n).use.length

theorem primrec_atomicPrefixBound : Primrec atomicPrefixBound :=
  Primrec.list_length.comp (Axiom.primrec_use.comp primrec_decodedAtom)

@[simp] theorem atomicPrefixBound_encode (a : Axiom) :
    atomicPrefixBound (Encodable.encode a) = a.use.length := by
  simp [atomicPrefixBound, decodedAtom]


/-- Literal membership in the finite set of encoded axioms. -/
theorem positiveMembershipTest_eq_true_iff_code (p : Nat × Nat) :
    positiveMembershipTest p = true ↔ ∃ a ∈
      (FiniteFunctional.functionalOfNat p.1).axioms, Encodable.encode a = p.2 := by
  simp [positiveMembershipTest_eq_true_iff, Encodable.decode₂_eq_some, and_comm]


end TuringJump.Forcing
