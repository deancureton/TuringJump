module

public import TuringJump.Models.NatSet.Model
public import TuringJump.Coding.Abstract.MembershipPairs

/-! Exact original ordered pairs in a transitive set's actual Nat presentation. -/
@[expose] public section
namespace TuringJump.Models
open Coding.AbstractMembershipPairs

theorem natSet_unorderedPair_iff {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (i j k : ℕ) :
    UnorderedPair (natSetRelation e) i j k ↔
      (e k).val.value = insert (e i).val.value {(e j).val.value} := by
  constructor
  · intro h
    apply ZFSet.ext
    intro u
    constructor
    · intro hu
      let U : membershipSetStructure N := ⟨⟨u⟩,hN _ (e k).property hu⟩
      let n := e.symm U
      have hn : (e n).val.value = u := congrArg (fun x : membershipSetStructure N => x.val.value)
        (e.apply_symm_apply U)
      have hm : natSetRelation e n k := by change _ ∈ _; rwa [hn]
      rcases (h n).mp hm with hi | hj
      · rw [← hn,hi]; simp
      · rw [← hn,hj]; simp
    · intro hu
      simp only [ZFSet.mem_insert_iff,ZFSet.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact (h i).mpr (Or.inl rfl)
      · exact (h j).mpr (Or.inr rfl)
  · intro hp n
    change (e n).val.value ∈ (e k).val.value ↔ _
    rw [hp]
    simp only [ZFSet.mem_insert_iff,ZFSet.mem_singleton]
    have hinj : Function.Injective (fun n : ℕ => (e n).val.value) := by
      intro a b hab
      exact e.injective (Subtype.ext (SetUniverse.ext hab))
    exact or_congr hinj.eq_iff hinj.eq_iff

theorem natSet_kuratowskiPair_iff {N : ZFSet} (e : ℕ ≃ membershipSetStructure N)
    (hN : N.IsTransitive) (i j k : ℕ) :
    KuratowskiPairR (natSetRelation e) i j k ↔
      (e k).val.value = ZFSet.pair (e i).val.value (e j).val.value := by
  constructor
  · rintro ⟨s,t,hs,ht,hp⟩
    rw [natSet_unorderedPair_iff e hN] at hs ht hp
    rw [hp,hs,ht]
    simp only [ZFSet.pair,ZFSet.pair_eq_singleton]
  · intro hp
    let x := (e i).val.value
    let y := (e j).val.value
    have hsN : ({x} : ZFSet) ∈ N := hN _ (e k).property (by
      rw [hp]
      exact ZFSet.mem_insert_iff.mpr (Or.inl rfl))
    have htN : insert x {y} ∈ N := hN _ (e k).property (by
      rw [hp]
      exact ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl)))
    let s := e.symm (⟨⟨{x}⟩,hsN⟩ : membershipSetStructure N)
    let t := e.symm (⟨⟨insert x {y}⟩,htN⟩ : membershipSetStructure N)
    have hs : (e s).val.value = {x} := congrArg (fun u : membershipSetStructure N => u.val.value)
      (e.apply_symm_apply _)
    have ht : (e t).val.value = insert x {y} := congrArg (fun u : membershipSetStructure N => u.val.value)
      (e.apply_symm_apply _)
    refine ⟨s,t,?_,?_,?_⟩ <;> rw [natSet_unorderedPair_iff e hN]
    · simpa only [x,ZFSet.pair_eq_singleton] using hs
    · exact ht
    · rw [hp,hs,ht]
      rfl

end TuringJump.Models
