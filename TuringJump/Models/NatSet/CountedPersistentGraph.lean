module

public import TuringJump.Models.NatSet.CountableSemantics
public import TuringJump.Models.NatSet.DegreeDomainPresentation
public import TuringJump.Models.NatSet.ModelArithmetic
public import TuringJump.Models.NatSet.PersistentGraphCapture

/-! Direct application to an actual original counting extension: its actual
surjection and retained arithmetic construct the same original persistent graph. -/
@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding.MembershipSyntax

theorem natSet_persistentGraph_mem_of_surjection {N : ZFSet}
    (e : ℕ ≃ membershipSetStructure N) (hN : N.IsTransitive)
    (hT : membershipSetStructure N ⊨ membershipTheory) (hw : omega.value ∈ N)
    (hAdd : naturalBinaryGraph (· + ·) ∈ N) (hMul : naturalBinaryGraph (· * ·) ∈ N)
    {I : Order.Ideal ClassicalDegree} (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (hp : ClassicalDegree.Persistent rho) (hz : ClassicalDegree.jump ⊥ ∈ I)
    (D g : ZFSet) (hD : D ∈ N) (hg : g ∈ N)
    (hCanonical : ∀ d, d ∈ D ↔ ∃ b : I, SetDegreeObjects.degreeObject b.val = d)
    (hNoJunk : ∀ p ∈ g, ∃ k ∈ omega.value, ∃ a ∈ D, p = ZFSet.pair k a)
    (hTotal : ∀ k ∈ omega.value, ∃! a : ZFSet, a ∈ D ∧ ZFSet.pair k a ∈ g)
    (hOnto : ∀ a ∈ D, ∃ k ∈ omega.value, ZFSet.pair k a ∈ g) :
    canonicalDegreeMapGraph hI rho ∈ N := by
  let := natMembershipStructure (natSetRelation e)
  let a := e.symm (⟨⟨naturalBinaryGraph (· + ·)⟩,hAdd⟩ : membershipSetStructure N)
  let m := e.symm (⟨⟨naturalBinaryGraph (· * ·)⟩,hMul⟩ : membershipSetStructure N)
  let d := e.symm (⟨⟨D⟩,hD⟩ : membershipSetStructure N)
  have hLiteral := natSet_arithmeticGraphAxiomsFormula e hN hT hw hAdd hMul
  have hcount := natSet_countableFormula_of_surjection e hN hw D g hD hg hNoJunk hTotal hOnto
  have hCanonical' : ∀ u, u ∈ (e d).val.value ↔
      ∃ b : I, SetDegreeObjects.degreeObject b.val = u := by
    simpa only [d,e.apply_symm_apply] using hCanonical
  obtain ⟨B,U,hBN,hU,hRange⟩ :=
    natSet_exists_idealPresentation e hN hT hw a m hLiteral I d hCanonical' hcount
  exact natSet_persistentGraph_mem e hN hT hw a m hLiteral hI rho hp hz B U hU hRange hBN

end TuringJump.Models
