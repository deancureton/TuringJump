module

public import TuringJump.Computability.Oracle.Computability

/-! Polymorphic closure operations for oracle recursion. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump

open Encodable Part

variable {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
variable {O : Set (ℕ →. ℕ)}

/-- Relative computation is closed under composition with a total relative map. -/
theorem recursiveIn_comp {f : β →. σ} {g : α → β}
    (hf : RecursiveIn O f) (hg : ComputableIn O g) :
    RecursiveIn O (fun a => f (g a)) :=
  (Nat.RecursiveIn.comp hf hg).of_eq fun n => by
    simp only [map_some, bind_eq_bind]
    rcases e : decode (α := α) n with - | a <;> simp [encodek]

/-- Composition for total maps between arbitrary primitive codable types. -/
theorem computableIn_comp_general {f : β → σ} {g : α → β}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => f (g a)) := recursiveIn_comp (f := fun b => Part.some (f b)) hf hg

/-- A relative computation may feed its result and original input to another. -/
theorem recursiveIn_bind {f : α →. β} {g : α → β →. σ}
    (hf : RecursiveIn O f) (hg : RecursiveIn₂ O g) :
    RecursiveIn O (fun a => (f a).bind (g a)) :=
  (Nat.RecursiveIn.comp hg (Nat.RecursiveIn.pair Nat.Partrec.some.recursiveIn hf)).of_eq
    fun n => by
      rcases e : decode (α := α) n <;> simp [Seq.seq, e, encodek]

/-- Interpret the optional output of a total relative computation as partial. -/
theorem recursiveIn_ofOption {f : α → Option σ} (hf : ComputableIn O f) :
    RecursiveIn O (fun a => (f a : Part σ)) :=
  recursiveIn_comp (Computable.ofOption Computable.id).recursiveIn hf

/-- Pair total relative computations on arbitrary primitive codable types. -/
theorem computableIn_pair_general {f : α → β} {g : α → σ}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => (f a, g a)) :=
  (Nat.RecursiveIn.pair hf hg).of_eq fun n => by
    cases decode (α := α) n <;> simp [Seq.seq]

theorem computableIn_bool_and {f g : α → Bool}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => f a && g a) :=
  computableIn_comp_general Primrec.and.computableIn (computableIn_pair_general hf hg)

theorem computableIn_bool_not {f : α → Bool} (hf : ComputableIn O f) :
    ComputableIn O (fun a => !(f a)) :=
  computableIn_comp_general Primrec.not.computableIn hf

/-- Map a total relative function over a partial relative result. -/
theorem recursiveIn_map {f : α →. β} {g : α → β → σ}
    (hf : RecursiveIn O f) (hg : ComputableIn₂ O g) :
    RecursiveIn O (fun a => (f a).map (g a)) := by
  simpa only [Part.bind_some_eq_map] using
    recursiveIn_bind hf (g := fun a x => Part.some (g a x)) hg

/-- Least search for a partial Boolean relative predicate. -/
theorem recursiveIn_rfind_general {p : α → ℕ →. Bool} (hp : RecursiveIn₂ O p) :
    RecursiveIn O (fun a => Nat.rfind (p a)) :=
  (Nat.RecursiveIn.rfind <|
      recursiveIn_map (g := fun (_ : α × ℕ) (b : Bool) => cond b (0 : ℕ) 1) hp
        ((Primrec.dom_bool fun b => cond b 0 1).comp Primrec.snd).computableIn).of_eq
    fun n => by
      rcases e : decode (α := α) n <;>
        simp [e, Nat.rfind_zero_none, Part.map_map, Part.map_id']

/-- Search a total relative sequence of optional outputs for its first value. -/
theorem recursiveIn_rfindOpt {f : α → ℕ → Option σ} (hf : ComputableIn₂ O f) :
    RecursiveIn O (fun a => Nat.rfindOpt (f a)) := by
  have ht : ComputableIn₂ O (fun a n => (f a n).isSome) :=
    computableIn_comp_general Primrec.option_isSome.computableIn hf
  exact recursiveIn_bind (recursiveIn_rfind_general ht)
    (recursiveIn_ofOption hf)

/-- Natural encoded-input version of optional search, for bounded interpreters. -/
theorem recursiveIn_rfindOpt_encoded {f : ℕ → ℕ → Option ℕ}
    (hf : ComputableIn O (fun p : ℕ => Encodable.encode (f p.unpair.1 p.unpair.2))) :
    Nat.RecursiveIn O (fun a => Nat.rfindOpt (f a)) := by
  have hf' : ComputableIn₂ O f := by
    change Nat.RecursiveIn O _
    exact (RecursiveIn.iff_nat.mp hf).of_eq (fun n => by simp)
  exact RecursiveIn.iff_nat.mp (recursiveIn_rfindOpt hf')

/-- Choose between total relative computations with a total relative Boolean test. -/
theorem computableIn_cond_general {c : α → Bool} {f g : α → σ}
    (hc : ComputableIn O c) (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => bif c a then f a else g a) := by
  have hp : Primrec (fun p : Bool × (σ × σ) => bif p.1 then p.2.1 else p.2.2) :=
    Primrec.cond .fst (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)
  exact computableIn_comp_general hp.computableIn
    (computableIn_pair_general hc (computableIn_pair_general hf hg))

/-- Substitute an actual reduction of the oracle throughout a relative computation. -/
theorem recursiveIn_of_setReducible {A B : Set ℕ} {f : α →. σ}
    (hAB : SetReducible A B) (hf : RecursiveIn {oracle A} f) :
    RecursiveIn {oracle B} f := by
  apply hf.subst
  intro g hg
  have he := Set.mem_singleton_iff.mp hg
  subst g
  exact hAB

/-- Total relative computations transport along actual oracle reductions. -/
theorem computableIn_of_setReducible {A B : Set ℕ} {f : α → σ}
    (hAB : SetReducible A B) (hf : ComputableIn {oracle A} f) :
    ComputableIn {oracle B} f := recursiveIn_of_setReducible hAB hf

end TuringJump
