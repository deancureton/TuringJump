module

public import TuringJump.Forcing.RuntimeSelection
public import TuringJump.Computability.RelativeCode.UniformInterpreter

/-! # Uniform continuation and effective component indices -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing.RuntimeSelection

open Encodable

theorem exists_uniform_continuation (B : Set ℕ) (width test : ℕ → ℕ)
    (hwidth : Primrec width) (htest : ComputableIn {oracle B} test)
    (hclosed : ∀ p, ListPrefixClosed (testedListTree (α := List Bool) test p))
    (hletters : ∀ p s, s ∈ testedListTree (α := List Bool) test p →
      ∀ row ∈ s, row.length = width p) :
    ∃ f : ℕ → List (List Bool) → ℕ → List Bool,
      ComputableIn {oracle (setJump B)}
        (fun x : (ℕ × List (List Bool)) × ℕ => f x.1.1 x.1.2 x.2) ∧
      ∀ p s, InfAbove (testedListTree test p) s →
        (∀ n, List.ofFn (fun i : Fin n => f p s i) ∈ testedListTree test p) ∧
        List.ofFn (fun i : Fin s.length => f p s i) = s := by
  let q : ℕ × List (List Bool) → Bool := fun p =>
    decide (characteristic (infInputs test) (Nat.pair p.1 (encode p.2)) = 1)
  have hInf : SetReducible (infInputs test) (setJump B) :=
    infAbove_dynamic_testedListTree_reducible_jump (fun p => rowAlphabet (width p))
      (primrec_rowAlphabet.comp hwidth)
      (by intro p s hs row hr; exact (mem_rowAlphabet _ _).mpr (hletters p s hs row hr))
      htest
  have hdecode : Primrec (fun n : ℕ => decide (n = 1)) :=
    (Primrec.eq.comp Primrec.id (.const 1)).decide
  have harg : Primrec (fun p : ℕ × List (List Bool) => Nat.pair p.1 (encode p.2)) :=
    Primrec₂.natPair.comp .fst (Primrec.encode.comp .snd)
  have hq : ComputableIn {oracle (setJump B)} q :=
    computableIn_comp_general hdecode.computableIn
      (computableIn_comp_general hInf harg.computableIn)
  have hqspec (p : ℕ) (s : List (List Bool)) :
      q (p,s) = true ↔ InfAbove (testedListTree test p) s := by
    simp [q, infInputs]
  exact exists_computableIn_prefix_path_finite_alphabet_family
    (testedListTree test) (fun p => rowAlphabet (width p)) hclosed
    (by intro p s hs row hr; exact (mem_rowAlphabet _ _).mpr (hletters p s hs row hr))
    hq hqspec

/-- Compile all coordinates of one continuation routine with one joint code.
Indices are primitive recursive in base, prefix code and coordinate. -/
theorem exists_indexed_continuation (B : Set ℕ) (width test : ℕ → ℕ)
    (hwidth : Primrec width) (htest : ComputableIn {oracle B} test)
    (hclosed : ∀ p, ListPrefixClosed (testedListTree (α := List Bool) test p))
    (hletters : ∀ p s, s ∈ testedListTree (α := List Bool) test p →
      ∀ row ∈ s, row.length = width p) :
    ∃ f : ℕ → List (List Bool) → ℕ → List Bool,
    ∃ indices : ℕ → ℕ → ℕ → ℕ,
      Primrec (fun p : (ℕ × ℕ) × ℕ => indices p.1.1 p.1.2 p.2) ∧
      (∀ base code i n,
        RelativeCode.evalNat (oracle (setJump B)) (indices base code i) n =
          Part.some (bif (f base (decodeList code) n).getD i false then 1 else 0)) ∧
      ∀ p s, InfAbove (testedListTree test p) s →
        (∀ n, List.ofFn (fun i : Fin n => f p s i) ∈ testedListTree test p) ∧
        List.ofFn (fun i : Fin s.length => f p s i) = s := by
  obtain ⟨f, hf, hspec⟩ := exists_uniform_continuation B width test hwidth htest
    hclosed hletters
  let value : ℕ → ℕ := fun p =>
    bif (f p.unpair.1.unpair.1.unpair.1
      (decodeList p.unpair.1.unpair.1.unpair.2) p.unpair.2).getD
        p.unpair.1.unpair.2 false then 1 else 0
  have hp : Primrec (fun p : ℕ => p.unpair.1) := Primrec.fst.comp Primrec.unpair
  have hs : Primrec (fun p : ℕ => p.unpair.2) := Primrec.snd.comp Primrec.unpair
  have hread : Primrec (fun p : ℕ =>
      decodeList (α := List Bool) p.unpair.1.unpair.1.unpair.2) :=
    Primrec.option_getD.comp (Primrec.decode.comp (hs.comp (hp.comp hp))) (.const [])
  have hargs := Primrec.pair
    (Primrec.pair (hp.comp (hp.comp hp)) hread) hs
  have hrow := computableIn_comp_general hf hargs.computableIn
  have hcoord := (Primrec.list_getD false).comp .fst .snd
  have hbit := computableIn_comp_general hcoord.computableIn
    (computableIn_pair_general hrow (hs.comp hp).computableIn)
  have hnum : Primrec (fun b : Bool => bif b then (1 : ℕ) else 0) :=
    Primrec.cond .id (.const 1) (.const 0)
  have hv : ComputableIn {oracle (setJump B)} value :=
    computableIn_comp_general hnum.computableIn hbit
  obtain ⟨c, hc⟩ := (RelativeCode.recursiveIn_iff_exists_eval _ _).mp hv
  let indices : ℕ → ℕ → ℕ → ℕ := fun base code i =>
    RelativeCode.specialize c (Nat.pair (Nat.pair base code) i)
  refine ⟨f, indices, ?_, ?_, hspec⟩
  · exact (RelativeCode.primrec_specialize c).comp
      (Primrec₂.natPair.comp
        (Primrec₂.natPair.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .fst)) .snd)
  · intro base code i n
    rw [RelativeCode.evalNat_specialize, hc]
    simp [value, Nat.unpair_pair]

/-- Actual finite component-index output, uniform in the tree parameter and its
runtime width. Each component is computed in B', while A join B' selects the
finite disagreements. No separate program is chosen for each width. -/
theorem exists_runtime_selector (A B : Set ℕ) (width test : ℕ → ℕ)
    (hwidth : Primrec width) (htest : ComputableIn {oracle B} test)
    (hclosed : ∀ p, ListPrefixClosed (testedListTree (α := List Bool) test p))
    (hletters : ∀ p s, s ∈ testedListTree (α := List Bool) test p →
      ∀ row ∈ s, row.length = width p) (hnot : ¬ SetReducible A B) :
    ∃ output : ℕ →. List ℕ,
      RecursiveIn {oracle (setJoin A (setJump B))} output ∧
      ∀ base,
        (∃ x : ℕ → List Bool, ∀ n,
          List.ofFn (fun i : Fin n => x i) ∈ testedListTree test base) →
        ∃ codes ∈ output base,
          codes.length = width base ∧
          ∃ x : ℕ → List Bool,
            (∀ n, List.ofFn (fun i : Fin n => x i) ∈ testedListTree test base) ∧
            ∀ i < width base,
              (∀ n, RelativeCode.evalNat (oracle (setJump B)) (codes.getD i 0) n =
                Part.some (bif (x n).getD i false then 1 else 0)) ∧
              ∃ n, (x n).getD i false ≠ decide (characteristic A n = 1) := by
  obtain ⟨f, indices, hi, heval, hspec⟩ :=
    exists_indexed_continuation B width test hwidth htest hclosed hletters
  let make : ℕ → ℕ → List ℕ := fun base code =>
    (List.range (width base)).map (indices base code)
  have hmake : Primrec₂ make := by
    have hindex : Primrec (fun p : (ℕ × ℕ) × ℕ => indices p.1.1 p.1.2 p.2) := hi
    exact (Primrec.list_map (Primrec.list_range.comp (hwidth.comp .fst))
      hindex.to₂).to₂
  let output : ℕ →. List ℕ := fun base =>
    (avoidingPrefixSearch A width test base).map (make base)
  have hout : RecursiveIn {oracle (setJoin A (setJump B))} output :=
    recursiveIn_map
      (recursiveIn_avoidingPrefixSearch A B width test hwidth htest hletters)
      hmake.computableIn
  refine ⟨output, hout, ?_⟩
  intro base hne
  have hd := avoidingPrefixSearch_dom A B width test base htest hnot
    (hclosed base) (hletters base) hne
  let code := (avoidingPrefixSearch A width test base).get hd
  have hc : code ∈ avoidingPrefixSearch A width test base := Part.get_mem hd
  obtain ⟨ha, hinf⟩ := avoidingPrefixSearch_spec A width test base code hc
  obtain ⟨hpath, hprefix⟩ := hspec base (decodeList code) hinf
  refine ⟨make base code, Part.mem_map (make base) hc, by simp [make], f base (decodeList code),
    hpath, ?_⟩
  intro i hiwidth
  constructor
  · intro n
    have higet : (make base code).getD i 0 = indices base code i := by
      have hi' : i < (make base code).length := by simpa [make] using hiwidth
      rw [List.getD_eq_getElem (make base code) 0 hi']
      simp [make]
    rw [higet]
    exact heval base code i n
  · obtain ⟨n, hn, hdiff⟩ := ha i hiwidth
    refine ⟨n, ?_⟩
    have hn' : n < (List.ofFn (fun i : Fin (decodeList (α := List Bool) code).length =>
        f base (decodeList code) i)).length := by simpa using hn
    have he : f base (decodeList code) n =
        (decodeList (α := List Bool) code).getD n [] := by
      have hh := congrArg (fun s : List (List Bool) => s.getD n []) hprefix
      simpa only [List.getD_eq_getElem _ _ hn', List.getElem_ofFn] using hh
    simpa only [he] using hdiff

end TuringJump.Forcing.RuntimeSelection
