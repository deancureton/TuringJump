module

public import TuringJump.Coding.Arithmetic.ColumnAvoidance
public import TuringJump.Coding.PerfectFusion.InsertionCones
public import TuringJump.Coding.Insertion.PairedComputability
public import TuringJump.Coding.Oracle.WordContinuity

/-! Actual bounded paired-path coding, source Step2's even-position half.
The same constructed parameter works for all positions and all original
E-computable paths, rather than only a separately named target family. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectFusion

open Forcing Encodable
attribute [local instance] Classical.propDecidable

/-- Construct the actual even-pair parameter from the original path family
and a supplied arithmetic generic, satisfying all finite-cone conditions. -/
theorem exists_even_paired_path_code (T : Set (List Bool)) (A E G : Set ℕ)
    (hAE : SetReducible A E)
    (hAll : ∀ n (X : Fin n → Set ℕ), Function.Injective X →
      (∀ i k, realPrefix (setReal (X i)) k ∈ T) → ProductCohenGeneric A X)
    (H : ℕ → Set ℕ) (hH : Function.Injective H)
    (hpaths : ∀ i k, realPrefix (setReal (H i)) k ∈ T)
    (hcomp : ComputableIn {oracle E} (fun p : ℕ × ℕ => characteristic (H p.1) p.2))
    (hG : ArithmeticallyCohenGeneric E G) :
    ∃ B : Set ℕ, SetReducible B (setJoin E G) ∧
      ∀ j (U : Set ℕ), SetReducible U E → PerfectTree.PathThrough T U →
        (SetReducible U (setJoin (setJoin A (H (2*j))) B) ↔
          U = H (2*j) ∨ U = H (2*j+1)) := by
  have hHi (i : ℕ) : SetReducible (H i) E := by
    have h := computableIn_comp_general
      (f := fun p : ℕ × ℕ => characteristic (H p.1) p.2)
      (g := fun n : ℕ => (i,n)) hcomp ((Primrec.const i).pair Primrec.id).computableIn
    exact h.of_eq (fun _ => rfl)
  let P := pairedInsertion H
  have hP : ComputableIn {oracle E} (fun p : ℕ × ℕ => characteristic (P p.1) p.2) :=
    computableIn_pairedInsertion E H hcomp
  let Y : ℕ → Set ℕ := fun m => setJoin A (H (2*m.unpair.1))
  let D : ℕ → Set ℕ := fun m => indexedSet E m.unpair.2
  let S : Set ℕ := {m | TotalBinary E m.unpair.2 ∧ PerfectTree.PathThrough T (D m) ∧
    D m ≠ H (2*m.unpair.1) ∧ D m ≠ H (2*m.unpair.1+1)}
  have hY (m : ℕ) (_ : m ∈ S) : SetReducible (Y m) E :=
    setJoin_reducible hAE (hHi _)
  have hD (m : ℕ) (hm : m ∈ S) : SetReducible (D m) E :=
    indexedSet_reducible E _ hm.1
  have hcone (m : ℕ) (hm : m ∈ S) (p : ColumnCondition) :
      ∃ C, SetReducible (Y m) C ∧
        (∀ i < p.commitment, SetReducible (P i) C) ∧ ¬ SetReducible (D m) C := by
    let F := List.range p.commitment
    let C := setJoin A (setJoin (H (2*m.unpair.1)) (finiteFamilyJoin P F))
    have hbase : SetReducible (Y m) C :=
      setJoin_reducible (setReducible_setJoin_left _ _)
        ((setReducible_setJoin_left _ _).trans (setReducible_setJoin_right _ _))
    refine ⟨C,hbase,?_,?_⟩
    · intro i hi
      exact (label_reducible_finiteFamilyJoin P F (by simpa [F] using hi)).trans
        ((setReducible_setJoin_right _ _).trans (setReducible_setJoin_right _ _))
    · exact pairedInsertion_finite_cone_not_reducible T A hAll H hH hpaths
        (D m) hm.2.1 m.unpair.1 hm.2.2.1 hm.2.2.2 F
  obtain ⟨B,hB,hcols,havoid⟩ := ColumnCondition.arithmetic_generic_columns_avoiding hG P hP
    Y D S hY hD hcone
  refine ⟨B,hB,?_⟩
  intro j U hUE hU
  have heven : SetReducible (H (2*j)) (setJoin (setJoin A (H (2*j))) B) :=
    (setReducible_setJoin_right _ _).trans (setReducible_setJoin_left _ _)
  have hmask : CohenGeneric A (H (2*j)) := by
    let X : Fin 1 → Set ℕ := fun _ => H (2*j)
    have hX : Function.Injective X := fun _ _ _ => Subsingleton.elim _ _
    exact (hAll 1 X hX (fun _ k => hpaths _ k)).coordinate 0
  have hpB : SetReducible (P j) B :=
    ((hcols j).2).trans (column_reducible B j)
  have hodd : SetReducible (H (2*j+1)) (setJoin (setJoin A (H (2*j))) B) :=
    (CohenInsertion.source_reducible _ _ (CohenInsertion.oddMask_infinite_of_generic hmask)).trans
      (setJoin_reducible (hpB.trans (setReducible_setJoin_right _ _)) heven)
  constructor
  · intro hred
    by_cases he : U = H (2*j)
    · exact Or.inl he
    by_cases ho : U = H (2*j+1)
    · exact Or.inr ho
    obtain ⟨e,hguard,heq⟩ := exists_totalBinary_index hUE
    have hm : Nat.pair j e ∈ S := by
      simp only [S,Set.mem_ofPred_eq,Nat.unpair_pair,D]
      exact ⟨hguard,heq ▸ hU,heq ▸ he,heq ▸ ho⟩
    have hn := havoid (Nat.pair j e) hm
    apply False.elim
    apply hn
    simpa only [D,Y,Nat.unpair_pair,heq] using hred
  · rintro (rfl | rfl)
    · exact heven
    · exact hodd

/-- Both alternating paired-path codes are constructed in the same supplied generic bound,
including every original E-computable path as a candidate. -/
theorem exists_paired_path_codes (T : Set (List Bool)) (A E G : Set ℕ)
    (hAE : SetReducible A E)
    (hAll : ∀ n (X : Fin n → Set ℕ), Function.Injective X →
      (∀ i k, realPrefix (setReal (X i)) k ∈ T) → ProductCohenGeneric A X)
    (H : ℕ → Set ℕ) (hH : Function.Injective H)
    (hpaths : ∀ i k, realPrefix (setReal (H i)) k ∈ T)
    (hcomp : ComputableIn {oracle E} (fun p : ℕ × ℕ => characteristic (H p.1) p.2))
    (hG : ArithmeticallyCohenGeneric E G) :
    ∃ B₀ B₁ : Set ℕ, SetReducible B₀ (setJoin E G) ∧ SetReducible B₁ (setJoin E G) ∧
      (∀ j (U : Set ℕ), SetReducible U E → PerfectTree.PathThrough T U →
        (SetReducible U (setJoin (setJoin A (H (2*j))) B₀) ↔
          U = H (2*j) ∨ U = H (2*j+1))) ∧
      (∀ j (U : Set ℕ), SetReducible U E → PerfectTree.PathThrough T U →
        (SetReducible U (setJoin (setJoin A (H (2*j+1))) B₁) ↔
          U = H (2*j+1) ∨ U = H (2*j+2))) := by
  obtain ⟨B₀,hB₀,heven⟩ := exists_even_paired_path_code T A E G hAE hAll H hH hpaths hcomp hG
  let H' : ℕ → Set ℕ := fun i => H (i+1)
  have hi : Function.Injective H' := fun i j he => Nat.add_right_cancel (hH he)
  have hp : ∀ i k, realPrefix (setReal (H' i)) k ∈ T := fun i k => hpaths (i+1) k
  have hc : ComputableIn {oracle E} (fun p : ℕ × ℕ => characteristic (H' p.1) p.2) :=
    computableIn_comp_general hcomp
      ((Primrec.succ.comp Primrec.fst).pair Primrec.snd).computableIn
  obtain ⟨B₁,hB₁,hodd⟩ := exists_even_paired_path_code T A E G hAE hAll H' hi hp hc hG
  refine ⟨B₀,B₁,hB₀,hB₁,heven,?_⟩
  simpa only [H',Nat.add_assoc] using hodd

end TuringJump.Coding.PerfectFusion
