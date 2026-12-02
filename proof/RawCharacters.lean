import Mathlib.Tactic

/-! The original symmetrized Dyck kernel, with h=2z and v=1-w.
All projection and partial-fraction identities below are polynomial
identities, so they also apply before dividing in any formal local ring. -/

namespace Elizalde.RawCharacters
variable {A : Type*} [CommRing A]

def p (c h w : A) := w^2-h^2-c^2*(1-w)^2

/-- The numerator of h p(w) G₁(w), with G₁=F₁/(1+c). -/
def gOne (c h w a : A) := c*w*(1-w) - (w^2-h^2) + (w-c*(1-w))*a

/-- Twice the symmetrized kernel, multiplied by h(w-h)(v-h)p(w)p(v).
The single-coordinate resolvents have p G₀=A+cv and h p G₁=gOne. -/
def symNumerator (c h w a b : A) :=
  let v := 1-w
  (h*(b+c*w)-gOne c h v b)*(v-h)*p c h w +
  (h*(a+c*v)-gOne c h w a)*(w-h)*p c h v +
  c*(1-h)*(v-w)*(gOne c h w a*(b+c*w)-gOne c h v b*(a+c*v))

def evenNum (c h w : A) := symNumerator c h w 0 0

/-- The numerator of the B-odd, A-even character after extracting B. -/
def oddNum (c h w : A) :=
  let v := 1-w
  (h-(v-c*w))*(v-h)*p c h w +
    c*(1-h)*(v-w)*(gOne c h w 0-(v-c*w)*c*v)

def mixedNum (c h w : A) := c*(1-h)*(1-2*w)*(1+c)*(2*w-1)

theorem character_decomposition (c h w a b : A) :
    symNumerator c h w a b = evenNum c h w + a*oddNum c h (1-w) +
      b*oddNum c h w + a*b*mixedNum c h w := by
  unfold evenNum symNumerator oddNum mixedNum gOne p
  ring

def affineSlope (c h : A) := (c+1)*(c^2-2*c*h-2*c+1)
def affine (c h w : A) :=
  -c^3+2*c^2*h+c^2+c*h+h + affineSlope c h*w

/-- R₀ splits into just two affine fractions, supported on opposite sides. -/
theorem even_partial (c h w : A) :
    (1+c^2)*evenNum c h w =
      (w-h)*(1-w-h)*(affine c h w*p c h (1-w) + affine c h (1-w)*p c h w) := by
  unfold evenNum symNumerator gOne p affine affineSlope
  ring

def oddLead (c : A) := (c-1)*(c+1)^2
def oddCubic (c h w : A) :=
  -(h-1)*(c^2-c*h+h^2-h) + w*((h-1)*(2*c^2-3*c*h+c-3*h+1) +
    w*(-(c+1)*(c^2+c*h-c+3*h-2) + w*oddLead c))

/-- The apparent pole at w=h cancels, including on the nonphysical sheet. -/
theorem odd_endpoint (c h w : A) :
    oddNum c h w = (w-h)*oddCubic c h w := by
  unfold oddNum oddCubic oddLead gOne p
  ring

def correction (c h w : A) :=
  -(h-1)*(c^2*h-c^2-2*c+h-3) + w*(-2*(c+1)*(3*h-4) +
    w*(-(c+1)*(2*c^2*h-3*c^2-2*h+7)-w*2*oddLead c))

/-- The cleared numerator of the repaired conic term before dividing by
h(1+c²)(1-h). This is MovingPole.conicNumerator with z=h/2. -/
def conic (c h w : A) :=
  -(c+1)*(1-2*w)*(1-w)*(1-w+h)*((1-c^2)*(w+h)+2*c^2)

/-- After the physical sheet B²=v²-h² is used, the difference between
2 B R_B and the conic summand has only right-hand poles.
Its remaining w-denominator is B p(1-w), a local unit at t=w=0. -/
theorem odd_regular_correction (c h w : A) :
    (1-w+h)*(1+c^2)*(1-h)*oddCubic c h w - conic c h w*p c h (1-w) =
      (1-w+h)*correction c h w*p c h w := by
  unfold oddCubic conic correction oddLead p
  ring

theorem affine_trace (c h : A) :
    affineSlope c h*(c-1) = (1-c^2)*(2*(-c^2+c*h+c-1)+(1+c^2)) := by
  unfold affineSlope
  ring

/-- The physical radical is asymptotic to 1-w. The cubic and the two
quadratic leading coefficients give the 1/w coefficient of B R_B. -/
theorem infinity_leading (c : A) : oddLead c*(c-1) = (1-c^2)^2 := by
  unfold oddLead
  ring

section Field
variable {F : Type*} [Field F]

/-- The original determinant U₁(w)F₀(v)−F₁(w)U₀(v), including the
normalizing factor 1/(1+c), expressed through Gₕ=Fₕ/(1+c). -/
def original (c h w a b : F) :=
  let v := 1-w
  let f := (w-a)/h/(a-c*v)
  let g := 1/(b-c*w)
  (1+c*(1-h)*f)/(w-h)*g - f*((1+c*(1-h)*g)/(v-h))

private theorem zero_entry (c h w a : F) (ha : a^2 = w^2-h^2) (hp : p c h w ≠ 0) :
    1/(a-c*(1-w)) = (a+c*(1-w))/p c h w := by
  have he : (a-c*(1-w))*(a+c*(1-w)) = p c h w := by
    unfold p
    linear_combination ha
  have hn : a-c*(1-w)≠0 := left_ne_zero_of_mul (he ▸ hp)
  field_simp
  linear_combination -he

private theorem one_entry (c h w a : F) (ha : a^2 = w^2-h^2) (hh : h≠0) (hp : p c h w ≠ 0) :
    (w-a)/h/(a-c*(1-w)) = gOne c h w a/(h*p c h w) := by
  rw [div_eq_mul_one_div ((w-a)/h), zero_entry c h w a ha hp]
  unfold gOne
  field_simp
  linear_combination (norm := ring_nf) -ha

/-- Extract the polynomial numerator from the actual raw, unsymmetrized
resolvent, and its reflection about 1/2, on the indicated sheets. -/
theorem original_symmetrized (c h w a b : F)
    (ha : a^2 = w^2-h^2) (hb : b^2 = (1-w)^2-h^2)
    (hh : h≠0) (hw : w-h≠0) (hv : 1-w-h≠0)
    (hp : p c h w ≠ 0) (hq : p c h (1-w)≠0) :
    (original c h w a b + original c h (1-w) b a) *
      (h*(w-h)*(1-w-h)*p c h w*p c h (1-w)) = symNumerator c h w a b := by
  have hz := zero_entry c h (1-w) b hb hq
  simp only [sub_sub_cancel] at hz
  have hf := one_entry c h (1-w) b hb hh hq
  simp only [sub_sub_cancel] at hf
  simp only [original, sub_sub_cancel, one_entry c h w a ha hh hp, zero_entry c h w a ha hp,
    hz, hf, symNumerator]
  field_simp
  ring

def evenValue (c h w : F) :=
  (affine c h w/p c h w + affine c h (1-w)/p c h (1-w))/(1+c^2)

def oddValue (c h w b : F) := b*oddCubic c h w/((1-w-h)*p c h w*p c h (1-w))

def mixedValue (c h w a b : F) :=
  a*b*mixedNum c h w/((w-h)*(1-w-h)*p c h w*p c h (1-w))

/-- Direct decomposition of 2h times the physical symmetrized kernel. -/
theorem original_components (c h w a b : F)
    (ha : a^2 = w^2-h^2) (hb : b^2 = (1-w)^2-h^2)
    (hh : h≠0) (hw : w-h≠0) (hv : 1-w-h≠0)
    (hp : p c h w ≠ 0) (hq : p c h (1-w)≠0) (hc : 1+c^2≠0) :
    h*(original c h w a b + original c h (1-w) b a) =
      evenValue c h w + oddValue c h w b + oddValue c h (1-w) a + mixedValue c h w a b := by
  let d := (w-h)*(1-w-h)*p c h w*p c h (1-w)
  have hd : d≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hw hv) hp) hq
  have ho := original_symmetrized c h w a b ha hb hh hw hv hp hq
  have hcO : h*(original c h w a b + original c h (1-w) b a)*d = symNumerator c h w a b := by
    convert ho using 1
    dsimp [d]
    ring
  have hr : evenValue c h w*d=evenNum c h w := by
    have he := even_partial c h w
    dsimp only [evenValue,d]
    field_simp
    linear_combination (norm := ring_nf) -he
  have hx : oddValue c h w b*d=b*oddNum c h w := by
    dsimp only [oddValue,d]
    rw [odd_endpoint]
    field_simp
  have hvx : oddValue c h (1-w) a*d=a*oddNum c h (1-w) := by
    dsimp only [oddValue,d]
    rw [odd_endpoint]
    simp only [sub_sub_cancel]
    field_simp
  have hm : mixedValue c h w a b*d=a*b*mixedNum c h w := by
    exact div_mul_cancel₀ _ hd
  apply mul_right_cancel₀ hd
  rw [hcO,add_mul,add_mul,add_mul,hr,hx,hvx,hm,character_decomposition]
  ring

end Field

end Elizalde.RawCharacters
