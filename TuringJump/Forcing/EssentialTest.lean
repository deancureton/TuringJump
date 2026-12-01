module

import TuringJump.Computability.List

public import TuringJump.Forcing.EssentialTree
public import TuringJump.Forcing.FiniteFunctionalCode
import Mathlib.Data.List.GetD

/-! # Runtime finite essential-tree obstruction tests

Rows and the tuple width are ordinary inputs. No family of programs is selected
nonuniformly as the tuple width varies.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing
namespace EssentialTest

local instance : DecidableRel Compatible := fun s t =>
  inferInstanceAs (Decidable (s <+: t ∨ t <+: s))

def column (w : List (List Bool)) (i : Nat) : BinaryString :=
  w.map (fun row => row.getD i false)

theorem primrec_column : Primrec₂ column :=
  Primrec.list_map .fst ((Primrec.list_getD false).comp .snd (Primrec.snd.comp .fst))

private theorem primrec_compatible : PrimrecRel Compatible := by
  exact Primrec.list_prefix.or Primrec.list_prefix.swap

/-- Input layout is `((baseIndex,candidateIndex),(width,rows))`. -/
def hits (p : (Nat × Nat) × (Nat × List (List Bool))) : Bool :=
  decide (∃ a ∈ FiniteFunctional.enumerationList p.1.2,
    a ∉ FiniteFunctional.enumerationList p.1.1 ∧
      ∃ i < p.2.1, Compatible a.use (column p.2.2 i))

theorem primrec_hits : Primrec hits := by
  have hc : PrimrecRel (fun (i : Nat) (p : Axiom × (Nat × List (List Bool))) =>
      Compatible p.1.use (column p.2.2 i)) :=
    primrec_compatible.comp (Axiom.primrec_use.comp (Primrec.fst.comp .snd))
      (primrec_column.comp (Primrec.snd.comp (Primrec.snd.comp .snd)) .fst)
  have hi : PrimrecRel (fun (a : Axiom) (p : Nat × List (List Bool)) =>
      ∃ i < p.1, Compatible a.use (column p.2 i)) :=
    (hc.exists_mem_list.comp
      (Primrec.list_range.comp (Primrec.fst.comp .snd)) Primrec.id).of_eq
      (by intro p; simp)
  have hm : PrimrecRel (fun (a : Axiom) (l : List Axiom) => a ∈ l) :=
    Primrec.eq.exists_mem_list.swap.of_eq (by intro p; simp)
  have ha : PrimrecRel (fun (a : Axiom) (p : Nat × (Nat × List (List Bool))) =>
      a ∉ FiniteFunctional.enumerationList p.1 ∧
        ∃ i < p.2.1, Compatible a.use (column p.2.2 i)) :=
    (hm.comp .fst (FiniteFunctional.primrec_enumerationList.comp (Primrec.fst.comp .snd))).not.and
      (hi.comp .fst (Primrec.snd.comp .snd))
  exact (ha.exists_mem_list.comp
    (FiniteFunctional.primrec_enumerationList.comp (Primrec.snd.comp .fst))
    ((Primrec.fst.comp .fst).pair .snd)).decide

@[simp] theorem column_vectors {k : Nat} (w : List (List.Vector Bool k)) (i : Fin k) :
    column (w.map List.Vector.toList) i.val = columnWord w i := by
  simp only [column, columnWord, List.map_map]
  congr 1
  funext v
  exact List.getD_eq_getElem _ _ (by simp)

/-- The runtime test has precisely the essential-tree hitting semantics. -/
theorem hits_eq_true_iff {k : Nat} (w : List (List.Vector Bool k)) (f g : Nat) :
    hits ((f,g),k,w.map List.Vector.toList) = true ↔
      ∃ a ∈ (FiniteFunctional.functionalOfNat g).axioms,
        a ∉ (FiniteFunctional.functionalOfNat f).axioms ∧
        ∃ i : Fin k, Compatible a.use (columnWord w i) := by
  simp only [hits, decide_eq_true_eq, FiniteFunctional.functionalOfNat_axioms,
    List.mem_toFinset]
  constructor
  · rintro ⟨a,ha,hn,i,hi,hc⟩
    refine ⟨a,ha,hn,⟨i,hi⟩,?_⟩
    exact (column_vectors w (⟨i,hi⟩ : Fin k)) ▸ hc
  · rintro ⟨a,ha,hn,i,hc⟩
    exact ⟨a,ha,hn,i.val,i.isLt,by simpa using hc⟩

/-- A candidate is a genuine functional extension missing every tuple coordinate. -/
def misses (p : (Nat × Nat) × (Nat × List (List Bool))) : Bool :=
  FiniteFunctional.functionalExtensionTest (p.1.2,p.1.1) && !hits p

theorem primrec_misses : Primrec misses :=
  Primrec.and.comp
    (FiniteFunctional.primrec_functionalExtensionTest.comp
      ((Primrec.snd.comp .fst).pair (Primrec.fst.comp .fst)))
    (Primrec.not.comp primrec_hits)

/-- Natural-index quantification ranges over every actual finite functional. -/
theorem essential_iff_forall_misses {k : Nat} (w : List (List.Vector Bool k))
    (f : Nat) (bad : Set FiniteFunctional) :
    Essential (FiniteFunctional.functionalOfNat f) bad k w ↔
      ∀ g, FiniteFunctional.functionalOfNat g ∈ bad →
        misses ((f,g),k,w.map List.Vector.toList) = false := by
  simp only [misses, Bool.and_eq_false_imp, Bool.not_eq_false']
  constructor
  · intro h g hg he
    exact (hits_eq_true_iff w f g).mpr
      (h _ hg ((FiniteFunctional.functionalExtensionTest_eq_true_iff _).mp he))
  · intro h G hG he
    obtain ⟨g,rfl⟩ := FiniteFunctional.functionalOfNat_surjective G
    exact (hits_eq_true_iff w f g).mp
      (h g hG ((FiniteFunctional.functionalExtensionTest_eq_true_iff _).mpr he))

end EssentialTest
end TuringJump.Forcing
