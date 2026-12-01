module

public import TuringJump.Coding.Index.Presentation

/-! One guarded natural index for an entire jointly computed family of sets.
The guard is literal total binary evaluation on every paired input. -/

@[expose] public section
namespace TuringJump.Coding

/-- Decode all components of one program, without assuming its totality. -/
def indexedDegreeFamily (B : Set ℕ) (e i : ℕ) : Set ℕ :=
  (Nat.pair i) ⁻¹' indexedSet B e

/-- Both bits of every component agree with the original program. -/
theorem evalNat_indexedDegreeFamily (B : Set ℕ) (e : ℕ) (he : TotalBinary B e)
    (i n : ℕ) :
    RelativeCode.evalNat (oracle B) e (Nat.pair i n) =
      Part.some (characteristic (indexedDegreeFamily B e i) n) := by
  rw [evalNat_eq_oracle_indexedSet B e he]
  classical
  simp [oracle, characteristic, indexedDegreeFamily]

/-- The single guard supplies an actual joint characteristic computation. -/
theorem computableIn_indexedDegreeFamily (B : Set ℕ) (e : ℕ)
    (he : TotalBinary B e) :
    ComputableIn {oracle B}
      (fun p : ℕ × ℕ => characteristic (indexedDegreeFamily B e p.1) p.2) := by
  have h := computableIn_comp_general (indexedSet_reducible B e he)
    Primrec₂.natPair.computableIn
  apply h.of_eq
  intro p
  classical
  simp [characteristic, indexedDegreeFamily]

/-- One joint computation yields one index, with literal evaluation correctness. -/
theorem exists_totalBinary_family_index {B : Set ℕ} {X : ℕ → Set ℕ}
    (hX : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (X p.1) p.2)) :
    ∃ e, TotalBinary B e ∧ (∀ i, indexedDegreeFamily B e i = X i) ∧
      ∀ i n, RelativeCode.evalNat (oracle B) e (Nat.pair i n) =
        Part.some (characteristic (X i) n) := by
  let S : Set ℕ := {m | m.unpair.2 ∈ X m.unpair.1}
  have hS : SetReducible S B := by
    rw [setReducible_iff_computableIn]
    have h := computableIn_comp_general hX Primrec.unpair.computableIn
    apply h.of_eq
    intro m
    classical
    simp [S, characteristic]
  obtain ⟨e,he,hs⟩ := exists_totalBinary_index hS
  have hfamily (i : ℕ) : indexedDegreeFamily B e i = X i := by
    ext n
    simp [indexedDegreeFamily, hs, S]
  refine ⟨e,he,hfamily,?_⟩
  intro i n
  rw [← hfamily i]
  exact evalNat_indexedDegreeFamily B e he i n


/-- Specialize a joint program to one component by effective syntax operations. -/
def componentIndex (p : ℕ × ℕ) : ℕ :=
  Encodable.encode (RelativeCode.comp (RelativeCode.ofNat p.1)
    (RelativeCode.pair (RelativeCode.const p.2)
      (RelativeCode.pair RelativeCode.left RelativeCode.right)))

theorem primrec_componentIndex : Primrec componentIndex := by
  unfold componentIndex
  simp only [RelativeCode.encode_comp, RelativeCode.encode_pair]
  exact RelativeCode.primrec_compIndex.comp
    (RelativeCode.primrec_encode_ofNat.comp .fst)
    (RelativeCode.primrec_pairIndex.comp
      (RelativeCode.primrec_encode_const.comp .snd) (.const _))

/-- Specialization preserves even partial evaluation, including malformed input codes. -/
theorem evalNat_componentIndex (B : Set ℕ) (e i n : ℕ) :
    RelativeCode.evalNat (oracle B) (componentIndex (e,i)) n =
      RelativeCode.evalNat (oracle B) e (Nat.pair i n) := by
  simp only [componentIndex, RelativeCode.evalNat, RelativeCode.ofNat_encode]
  simp only [RelativeCode.eval, RelativeCode.eval_const, Seq.seq, Part.coe_some,
    Part.map_eq_map, Part.map_some, Part.bind_some, Nat.pair_unpair]
  exact Part.bind_some _ _

theorem totalBinary_componentIndex (B : Set ℕ) (e i : ℕ)
    (he : TotalBinary B e) : TotalBinary B (componentIndex (e,i)) := by
  intro n
  simpa only [evalNat_componentIndex] using he (Nat.pair i n)

theorem indexedSet_componentIndex (B : Set ℕ) (e i : ℕ) :
    indexedSet B (componentIndex (e,i)) = indexedDegreeFamily B e i := by
  ext n
  simp [indexedSet, indexedDegreeFamily, evalNat_componentIndex]

end TuringJump.Coding
