module

public import TuringJump.Forcing.PiTwoTree
public import TuringJump.Forcing.ProtectionPath
public import TuringJump.Forcing.RuntimePath

/-! # Realized second-level avoiding protection selection

The output consists of actual total program indices in B'', selected by one
partial program in A join B''. All forcing properties refer to the reals
computed by those indices.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

open Encodable

theorem exists_piTwo_protection_selector (A B : Set Nat)
    (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (hb : ComputableIn {oracle B} body) (hnot : ¬ SetReducible A (setJump B)) :
    ∃ output : Nat →. List Nat,
      RecursiveIn {oracle (setJoin A (setJump (setJump B)))} output ∧
      ∀ f z k : Nat,
        (∃ L : List Real, L.length = k ∧
          ForcesPiTwo ⟨FiniteFunctional.functionalOfNat f,L⟩
            (fun m n => (body (z,(m,n))).asFormula)) →
        ∃ codes ∈ output (encode (f,z,k)), codes.length = k ∧
          ProgramsTotal (setJump (setJump B)) codes ∧
          characteristicReal A ∉ codes.map (programReal (setJump (setJump B))) ∧
          ForcesPiTwo ⟨FiniteFunctional.functionalOfNat f,
            codes.map (programReal (setJump (setJump B)))⟩
            (fun m n => (body (z,(m,n))).asFormula) := by
  let width : Nat → Nat := fun p => (PiOnePresentation.config p).2.2
  have hw : Primrec width := Primrec.snd.comp
    (Primrec.snd.comp PiOnePresentation.primrec_config)
  obtain ⟨output,hout,hs⟩ := RuntimeSelection.exists_runtime_selector A (setJump B)
    width (PiTwoTree.reject body) hw (PiTwoTree.computableIn_reject_of_computableIn hb)
    (PiTwoTree.prefixClosed body)
    (by intro p s ht row hr; exact (mem_rowAlphabet _ _).mp (PiTwoTree.letters body p s ht row hr))
    hnot
  refine ⟨output,hout,?_⟩
  intro f z k hforce
  let F := FiniteFunctional.functionalOfNat f
  let bad := piTwoCounterFamily F (fun m n => (body (z,(m,n))).asFormula)
  obtain ⟨Y,hY⟩ := (essential_all_levels_iff_exists_path F bad k).mp
    ((piTwo_essential_all_levels_iff F _ k).mpr hforce)
  have hne : ∃ x : Nat → List Bool, ∀ n,
      List.ofFn (fun i : Fin n => x i) ∈
        testedListTree (PiTwoTree.reject body) (encode (f,z,k)) := by
    refine ⟨fun n => (Y n).toList,?_⟩
    intro n
    rw [PiTwoTree.mem_testedListTree_iff]
    have hh := (RawEssential.map_vectors_mem_iff F bad k _).mpr (hY n)
    simpa only [List.map_ofFn, Function.comp_def, F, bad] using hh
  obtain ⟨codes,hcodes,hlen,x,hx,hi⟩ := hs (encode (f,z,k)) hne
  have hwidth : width (encode (f,z,k)) = k := by simp [width,PiOnePresentation.config]
  rw [hwidth] at hlen hi
  have he := fun i hik => (hi i hik).1
  have hd := fun i hik => (hi i hik).2
  refine ⟨codes,hcodes,hlen,programsTotal_of_path _ codes x k hlen he,
    not_mem_programs_of_disagreements A _ codes x k hlen he hd,?_⟩
  have hxraw : ∀ n, List.ofFn (fun i : Fin n => x i) ∈ RawEssential.tree F bad k := by
    intro n
    exact (PiTwoTree.mem_testedListTree_iff body f z k _).mp (hx n)
  have hblock := blockingList_pathTuple F bad k x hxraw
  rw [programs_eq_pathTuple _ codes x k hlen he]
  apply (piTwoCounterFamily_no_extension_iff F _ (pathTuple x k)).mp
  intro G hG hq
  exact (blockingList_iff_no_extension F bad (pathTuple x k)).mp hblock ⟨G,hG,hq⟩

/-- First-level targets use concrete dummy-quantifier padding. The selected
programs are still in B'', so the same stage oracle suffices for either branch. -/
theorem exists_piOne_protection_selector (A B : Set Nat)
    (body : Nat × Nat → FiniteOracleTest)
    (hb : ComputableIn {oracle B} body) (hnot : ¬ SetReducible A (setJump B)) :
    ∃ output : Nat →. List Nat,
      RecursiveIn {oracle (setJoin A (setJump (setJump B)))} output ∧
      ∀ f z k : Nat,
        (∃ L : List Real, L.length = k ∧
          ForcesPiOne ⟨FiniteFunctional.functionalOfNat f,L⟩
            (fun m => (body (z,m)).asFormula)) →
        ∃ codes ∈ output (encode (f,z,k)), codes.length = k ∧
          ProgramsTotal (setJump (setJump B)) codes ∧
          characteristicReal A ∉ codes.map (programReal (setJump (setJump B))) ∧
          ForcesPiOne ⟨FiniteFunctional.functionalOfNat f,
            codes.map (programReal (setJump (setJump B)))⟩
            (fun m => (body (z,m)).asFormula) := by
  let pad : Nat × (Nat × Nat) → FiniteOracleTest := fun p => body (p.1,p.2.1)
  have hp : ComputableIn {oracle B} pad :=
    computableIn_comp_general (f := body) hb
      (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)).computableIn
  obtain ⟨output,hout,hs⟩ := exists_piTwo_protection_selector A B pad hp hnot
  refine ⟨output,hout,?_⟩
  intro f z k hforce
  have hh : ∃ L : List Real, L.length = k ∧
      ForcesPiTwo ⟨FiniteFunctional.functionalOfNat f,L⟩
        (fun m n => (pad (z,(m,n))).asFormula) := by
    obtain ⟨L,hlen,hf⟩ := hforce
    exact ⟨L,hlen,(forcesPiTwo_pad_piOne_iff _ _).mpr hf⟩
  obtain ⟨codes,hcodes,hlen,htotal,hnotA,hf⟩ := hs f z k hh
  exact ⟨codes,hcodes,hlen,htotal,hnotA,(forcesPiTwo_pad_piOne_iff _ _).mp hf⟩

end TuringJump.Forcing
