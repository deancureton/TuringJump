module

public import TuringJump.Coding.PerfectTrees.PathIndependence
public import TuringJump.Coding.PerfectFusion.GenericBlock
public import TuringJump.Cohen.Insertion.Nonreducibility

/-! Finite paired insertion cones for an injectively named family of paths.
All genericity is obtained from the given all-path product genericity theorem. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectFusion
open Forcing

/-- The source is the odd member and the mask is the even member. -/
def pairedInsertion (H : ℕ → Set ℕ) (i : ℕ) : Set ℕ :=
  CohenInsertion.insertSet (H (2*i+1)) (H (2*i))

private theorem pair_generic_over_tail (T : Set (List Bool)) (A : Set ℕ)
    (hAll : ∀ n (X : Fin n → Set ℕ), Function.Injective X →
      (∀ i n, realPrefix (setReal (X i)) n ∈ T) → ProductCohenGeneric A X)
    (H : ℕ → Set ℕ) (hH : Function.Injective H)
    (hp : ∀ i n, realPrefix (setReal (H i)) n ∈ T)
    (i : ℕ) (L : List ℕ) (hL : L.Nodup)
    (ho : 2*i+1 ∉ L) (he : 2*i ∉ L) :
    ProductCohenGeneric (setJoin A (finiteFamilyJoin H L))
      (Fin.cons (H (2*i+1)) (Fin.cons (H (2*i)) Fin.elim0)) := by
  let p : Fin 2 → ℕ := Fin.cons (2*i+1) (Fin.cons (2*i) Fin.elim0)
  let f : Fin (2+L.length) → ℕ := Fin.addCases p L.get
  have hf : Function.Injective f := by
    intro a b
    refine Fin.addCases (fun x => ?_) (fun x => ?_) a <;>
      refine Fin.addCases (fun y => ?_) (fun y => ?_) b <;> intro hab
    · have hxy : x = y := by fin_cases x <;> fin_cases y <;> simp_all [f,p]
      exact congrArg (fun x : Fin 2 => x.castAdd L.length) hxy
    · have hy := List.get_mem L y
      fin_cases x <;> simp [f,p] at hab <;> simp_all
    · have hx := List.get_mem L x
      fin_cases y <;> simp [f,p] at hab <;> simp_all
    · have hxy := List.nodup_iff_injective_get.mp hL (by simpa [f] using hab)
      exact congrArg (Fin.natAdd 2) hxy
  have hg := (hAll _ (H ∘ f) (hH.comp hf) (fun a => hp (f a))).first_block
  have ht : lastBlock (H ∘ f) = fun a => H (L.get a) := by
    funext a
    simp [lastBlock,f]
  have hb : firstBlock (H ∘ f) =
      Fin.cons (H (2*i+1)) (Fin.cons (H (2*i)) Fin.elim0) := by
    funext a
    fin_cases a <;> simp [firstBlock,f,p]
  simpa only [ht,hb,finiteTupleJoin_get] using hg

/-- No path other than the two members of pair `j` is computed by any finite
collection of paired insertions, even with the even member of pair `j`. -/
theorem pairedInsertion_finite_cone_not_reducible (T : Set (List Bool)) (A : Set ℕ)
    (hAll : ∀ n (X : Fin n → Set ℕ), Function.Injective X →
      (∀ i n, realPrefix (setReal (X i)) n ∈ T) → ProductCohenGeneric A X)
    (H : ℕ → Set ℕ) (hH : Function.Injective H)
    (hp : ∀ i n, realPrefix (setReal (H i)) n ∈ T)
    (U : Set ℕ) (hU : ∀ n, realPrefix (setReal U) n ∈ T)
    (j : ℕ) (hUe : U ≠ H (2*j)) (hUo : U ≠ H (2*j+1)) :
    ∀ F : List ℕ, ¬ SetReducible U
      (setJoin A (setJoin (H (2*j)) (finiteFamilyJoin (pairedInsertion H) F))) := by
  classical
  intro F hred
  by_cases hu : ∃ i ∈ F, U = H (2*i+1) ∨ U = H (2*i)
  · obtain ⟨i,hi,hui⟩ := hu
    have hij : i ≠ j := by rintro rfl; exact hui.elim hUo hUe
    let L := (2*j :: (F.filter (· ≠ i)).flatMap (fun r => [2*r+1,2*r])).dedup
    have memL (r : ℕ) (hr : r ∈ F) (hri : r ≠ i) :
        2*r+1 ∈ L ∧ 2*r ∈ L := by
      simp only [L,List.mem_dedup,List.mem_cons,List.mem_flatMap,List.mem_filter,decide_eq_true_eq]
      constructor <;> right
      · exact ⟨r,⟨hr,hri⟩,by simp⟩
      · exact ⟨r,⟨hr,hri⟩,by simp⟩
    have hex (n : ℕ) (hn : n ∈ L) : n ≠ 2*i+1 ∧ n ≠ 2*i := by
      simp only [L,List.mem_dedup,List.mem_cons,List.mem_flatMap,List.mem_filter,decide_eq_true_eq] at hn
      rcases hn with rfl | ⟨r,⟨hr,hri⟩,hn⟩
      · constructor <;> omega
      · simp only [List.not_mem_nil,or_false] at hn
        rcases hn with rfl | rfl <;> constructor <;> omega
    have hg := pair_generic_over_tail T A hAll H hH hp i L
      (List.nodup_dedup _) (fun h => (hex _ h).1 rfl) (fun h => (hex _ h).2 rfl)
    let B := setJoin (setJoin A (finiteFamilyJoin H L)) (pairedInsertion H i)
    have htail : SetReducible (finiteFamilyJoin H L) B :=
      (setReducible_setJoin_right _ _).trans (setReducible_setJoin_left _ _)
    have hC : SetReducible (finiteFamilyJoin (pairedInsertion H) F) B := by
      apply (finiteFamilyJoin_reducible_iff _ _ _).mpr
      intro r hr
      by_cases hri : r = i
      · subst r; exact setReducible_setJoin_right _ _
      · obtain ⟨ho,he⟩ := memL r hr hri
        exact (CohenInsertion.insertSet_reducible _ _).trans (setJoin_reducible
          ((label_reducible_finiteFamilyJoin H L ho).trans htail)
          ((label_reducible_finiteFamilyJoin H L he).trans htail))
    have hbase : SetReducible
        (setJoin A (setJoin (H (2*j)) (finiteFamilyJoin (pairedInsertion H) F))) B :=
      setJoin_reducible
        ((setReducible_setJoin_left _ _).trans (setReducible_setJoin_left _ _))
        (setJoin_reducible
          ((label_reducible_finiteFamilyJoin H L (by simp [L])).trans htail) hC)
    rcases hui with rfl | rfl
    · exact CohenInsertion.source_not_reducible_join_insertSet hg (hred.trans hbase)
    · exact CohenInsertion.mask_not_reducible_join_insertSet hg (hred.trans hbase)
  · let L := (2*j :: F.flatMap (fun r => [2*r+1,2*r])).dedup
    have hne (n : ℕ) (hn : n ∈ L) : U ≠ H n := by
      simp only [L,List.mem_dedup,List.mem_cons,List.mem_flatMap] at hn
      rcases hn with rfl | ⟨r,hr,hn⟩
      · exact hUe
      · simp only [List.not_mem_nil,or_false] at hn
        rcases hn with rfl | rfl
        · exact fun h => hu ⟨r,hr,Or.inl h⟩
        · exact fun h => hu ⟨r,hr,Or.inr h⟩
    let X : Fin (L.length+1) → Set ℕ := Fin.cons U (fun a => H (L.get a))
    have hx : Function.Injective X := by
      intro a b
      refine Fin.cases (fun b => ?_) (fun a b => ?_) a b
      · refine Fin.cases (fun _ => rfl) (fun b h => ?_) b
        exact False.elim (hne _ (List.get_mem L b) h)
      · refine Fin.cases (fun h => ?_) (fun b h => ?_) b
        · exact False.elim (hne _ (List.get_mem L a) h.symm)
        · exact congrArg Fin.succ (List.nodup_iff_injective_get.mp (List.nodup_dedup _)
            (hH h))
    have hxp : ∀ a n, realPrefix (setReal (X a)) n ∈ T := by
      intro a; exact Fin.cases hU (fun b => hp (L.get b)) a
    have hg := (hAll _ X hx hxp).not_reducible_zero
    have ht : tailTupleJoin X = finiteFamilyJoin H L := finiteTupleJoin_get H L
    rw [ht] at hg
    apply hg
    apply hred.trans
    apply setJoin_reducible (setReducible_setJoin_left _ _)
    apply setJoin_reducible
    · exact (label_reducible_finiteFamilyJoin H L (by simp [L])).trans
        (setReducible_setJoin_right _ _)
    · apply (finiteFamilyJoin_reducible_iff _ _ _).mpr
      intro r hr
      have hm : 2*r+1 ∈ L ∧ 2*r ∈ L := by
        simp only [L,List.mem_dedup,List.mem_cons,List.mem_flatMap]
        constructor <;> right
        · exact ⟨r,hr,by simp⟩
        · exact ⟨r,hr,by simp⟩
      exact (CohenInsertion.insertSet_reducible _ _).trans (setJoin_reducible
        ((label_reducible_finiteFamilyJoin H L hm.1).trans (setReducible_setJoin_right _ _))
        ((label_reducible_finiteFamilyJoin H L hm.2).trans (setReducible_setJoin_right _ _)))

end TuringJump.Coding.PerfectFusion
