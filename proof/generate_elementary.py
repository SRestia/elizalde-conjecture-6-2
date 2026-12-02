"""Generate integral numerator tables for the radical; Lean checks the input recurrence."""
from pathlib import Path
from flint import fmpz_mpoly_ctx

r = fmpz_mpoly_ctx.get(("c", "x"))
c, x = r.gens()
dd = 2*x + c*(x*x+1)
t = c*(1-x*x)
k = x*x+1+2*c*x
g = 4*x*x-t*t
h = (1-x*x)*(2*x-t)*k
j = k*h*g
n = (1+c*x)*(2*x-c*(x*x+1))
lines = ["/-! Integer numerators, verified independently in ElementaryQ. -/", "namespace Elizalde.ElementaryData", ""]
for i in range(6):
    coeff = n.to_dict()
    dx = int(n.degrees()[1])
    for v in range(dx+1):
        dc = max([a for a,b in coeff if b==v], default=-1)
        row = [int(coeff.get((u,v), 0)) for u in range(dc+1)]
        lines.append(f"def n{i}_{v} : List Int := {row}")
    lines.append(f"def n{i} : List (List Int) := [" + ", ".join(f"n{i}_{v}" for v in range(dx+1)) + "]")
    log = -2*(i+1)*k*g*h.derivative("x")+(1-2*i)*k*h*g.derivative("x")-4*i*h*g*k.derivative("x")
    n = -dd**2*(2*j*n.derivative("x")+log*n)
lines.append("end Elizalde.ElementaryData")
Path(__file__).with_name("ElementaryData.lean").write_text("\n".join(lines)+"\n",encoding="utf-8")
