import PackedHermiteCore

namespace Elizalde.PackedHermite

/-- A map interpreting an arithmetic circuit commutes with its three gates. -/
structure Respects (o : Ops α) (p : Ops β) (f : α → β) : Prop where
  lit : ∀ k, f (o.lit k) = p.lit k
  add : ∀ x y, f (o.add x y) = p.add (f x) (f y)
  mul : ∀ x y, f (o.mul x y) = p.mul (f x) (f y)

namespace Respects

set_option linter.unusedSimpArgs false

variable {o : Ops α} {p : Ops β} {f : α → β}

theorem map_plus (h : Respects o p f) (a b : Poly α) :
    (plus o.add a b).map f = plus p.add (a.map f) (b.map f) := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys => simp [plus, h.add, ih]

theorem map_scale (h : Respects o p f) (x : α) (xs : List α) :
    (xs.map (o.mul x)).map f = (xs.map f).map (p.mul (f x)) := by
  simp [List.map_map, Function.comp_def, h.mul]

theorem map_times (h : Respects o p f) (a b : Poly α) :
    (times (o.lit 0) o.add o.mul a b).map f =
      times (p.lit 0) p.add p.mul (a.map f) (b.map f) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [times, List.map_cons, h.map_plus, h.map_scale, h.lit, ih]

theorem pc (h : Respects o p f) : Respects (PackedHermite.pc o) (PackedHermite.pc p) (List.map f) :=
  ⟨by simp [PackedHermite.pc,h.lit], h.map_plus, h.map_times⟩

theorem jc (h : Respects o p f) : Respects (PackedHermite.jc o) (PackedHermite.jc p) (List.map f) :=
  ⟨by simp [PackedHermite.jc,h.lit], h.map_plus,
   by intro a b; simp only [PackedHermite.jc,List.map_take,h.map_times]⟩

theorem zeroCoeff (h : Respects o p f) (xs : List α) :
    f (atZero o xs) = atZero p (xs.map f) := by
  cases xs <;> simp [atZero,h.lit]

theorem coeff (h : Respects o p f) (xs : List α) (i : Nat) :
    f (coef o xs i) = coef p (xs.map f) i := by
  simp only [coef,List.getElem?_map]
  cases xs[i]? <;> simp [h.lit]

theorem map_horner (h : Respects o p f) (g : γ → α) (v : α) (xs : List γ) :
    f (horner o g v xs) = horner p (fun x => f (g x)) (f v) xs := by
  induction xs <;> simp_all [horner,h.lit,h.add,h.mul]

theorem map_deriv {scale : Nat → α → α} {scale' : Nat → β → β}
    (hs : ∀ i a, f (scale i a) = scale' i (f a)) (xs : List α) :
    (deriv scale xs).map f = deriv scale' (xs.map f) := by
  unfold deriv
  rw [← List.map_tail,← List.map_zipIdx]
  simp [List.map_map,Function.comp_def,Prod.map,hs]

abbrev mapJ (f : α → β) := List.map (List.map f)

theorem jscale (h : Respects o p f) (k : Int) (x : Jet α) :
    mapJ f (PackedHermite.jscale o k x) = PackedHermite.jscale p k (mapJ f x) := by
  simp [mapJ,PackedHermite.jscale,List.map_map,Function.comp_def,h.mul,h.lit]

theorem jderiv (h : Respects o p f) (xs : Jet α) :
    mapJ f (PackedHermite.jderiv o xs) = PackedHermite.jderiv p (mapJ f xs) := by
  apply map_deriv
  intro i a
  rw [h.map_scale,h.lit]

theorem advance (h : Respects o p f) (s z : α) (q rv rg vg : Jet α)
    (state : Poly α × Jet α) (item : List (List Int) × Nat) :
    Prod.map (List.map f) (mapJ f) (PackedHermite.advance o s z q rv rg vg state item) =
      PackedHermite.advance p (f s) (f z) (mapJ f q) (mapJ f rv) (mapJ f rg) (mapJ f vg)
        (Prod.map (List.map f) (mapJ f) state) item := by
  rcases state with ⟨a,b⟩
  rcases item with ⟨c,i⟩
  by_cases hi : i < 5 <;> simp only [PackedHermite.advance,hi,if_true,if_false,
    Prod.map, mapJ, h.pc.add, h.pc.mul, h.pc.zeroCoeff,
    h.map_scale, h.map_horner, h.lit, h.pc.jc.add, h.pc.jc.mul, h.jderiv,
    h.jscale, List.map_take]

theorem through_fold (φ : α → β) (g : α → γ → α) (g' : β → γ → β)
    (h : ∀ a i, φ (g a i) = g' (φ a) i) (xs : List γ) (a : α) :
    φ (xs.foldl g a) = xs.foldl g' (φ a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih,h]

theorem initial (h : Respects o p f) (s z : α) :
    let x := PackedHermite.initial o s z
    let y := PackedHermite.initial p (f s) (f z)
    mapJ f x.r = y.r ∧ mapJ f x.v = y.v ∧ mapJ f x.z = y.z ∧ mapJ f x.p = y.p := by
  simp only [PackedHermite.initial,Id.run, pure,Bind.bind, id, h.pc.jc.add, h.pc.jc.mul,
    h.pc.jc.lit, mapJ,List.map_cons,List.map_nil,h.lit,h.add,h.mul,true_and]

theorem advance_all (h : Respects o p f) (s z : α) (q rv rg vg : Jet α)
    (w : Jet α) (input : Input) :
    List.map f (input.zipIdx.foldl (PackedHermite.advance o s z q rv rg vg) ([],w)).1 =
      (input.zipIdx.foldl (PackedHermite.advance p (f s) (f z) (mapJ f q) (mapJ f rv)
        (mapJ f rg) (mapJ f vg)) ([],mapJ f w)).1 := by
  exact congrArg Prod.fst (through_fold _ _ _ (h.advance s z q rv rg vg) input.zipIdx ([],w))

theorem build (h : Respects o p f) (s z : α) (input : Input) :
    let a := PackedHermite.build o s z input
    let b := PackedHermite.build p (f s) (f z) input
    a.h.map f = b.h ∧ a.a.map f = b.a ∧ a.g.map f = b.g ∧ f a.lead = b.lead := by
  obtain ⟨hr,hv,hz,hp⟩ := h.initial s z
  have hd (xs : Poly α) : (deriv (fun n => o.mul (o.lit n)) xs).map f =
      deriv (fun n => p.mul (p.lit n)) (xs.map f) := by
    apply map_deriv
    intro n a
    rw [h.mul,h.lit]
  simp only [PackedHermite.build, Id.run, pure, h.advance_all, h.pc.jc.mul,h.pc.add,h.pc.mul,
    h.jscale,h.jderiv,h.pc.zeroCoeff,h.coeff,h.map_scale,hd,h.lit,hr,hv,hz,hp,true_and]

theorem clear (h : Respects o p f) (a g : Poly α) (lead : α) (row : Poly α) (k : Nat) :
    (PackedHermite.clear o a g lead row k).map f =
      PackedHermite.clear p (a.map f) (g.map f) (f lead) (row.map f) k := by
  unfold PackedHermite.clear
  simp only [List.map_map,Function.comp_def]
  apply congrArg (fun t => (List.range (k+4)).map t)
  funext j
  by_cases hh : j+1<k <;> by_cases hj : j<k <;>
    simp only [hh,hj,if_true,if_false,h.add,h.mul,h.lit,h.coeff]

theorem run (h : Respects o p f) (s z : α) (input : Input) :
    (PackedHermite.run o s z input).map f = PackedHermite.run p (f s) (f z) input := by
  obtain ⟨hh,ha,hg,hl⟩ := h.build s z input
  simp only [PackedHermite.run, through_fold _ _ _ (h.clear _ _ _),hh,ha,hg,hl]

theorem clearFull (h : Respects o p f) (a g : Poly α) (lead : α) (row : Poly α) (k : Nat) :
    (PackedHermite.clearFull o a g lead row k).map f =
      PackedHermite.clearFull p (a.map f) (g.map f) (f lead) (row.map f) k := by
  simp only [PackedHermite.clearFull,h.map_plus,h.map_scale,List.map_append,List.map_replicate,
    h.mul,h.lit,h.coeff]

theorem runFull (h : Respects o p f) (s z : α) (input : Input) :
    (PackedHermite.runFull o s z input).map f = PackedHermite.runFull p (f s) (f z) input := by
  obtain ⟨hh,ha,hg,hl⟩ := h.build s z input
  simp only [PackedHermite.runFull, through_fold _ _ _ (h.clearFull _ _ _),hh,ha,hg,hl]

end Respects
end Elizalde.PackedHermite
