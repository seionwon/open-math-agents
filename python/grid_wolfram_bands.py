"""Build a standalone Wolfram Language package from the four audited bands."""
from pathlib import Path
import csv


def dense_rows(n,k,dual):
    rank=(n-1)**2 if dual else n*n-1
    source=Path('grid-rank-bands')/f"grid-{n}-{'dual-' if dual else ''}top-{k}.csv"
    table=[{} for _ in range(k+1)]
    for row in csv.DictReader(source.open()):
        i,j,z=(int(row[x]) for x in ('x_degree','y_degree','coefficient'))
        degree,other=(j,i) if dual else (i,j)
        table[rank-degree][other]=z
    return '{\n'+',\n'.join('{'+','.join(str(t.get(j,0)) for j in range(max(t)+1))+'}' for t in table)+'\n}'


lines=['(* Exact leading coefficient bands of the 15 and 16 vertex-side open square grids. *)',
       'BeginPackage["OpenGridTutteBands`"];',
       'OpenGridBandCoefficient::usage = "OpenGridBandCoefficient[n,i,j] gives the exact coefficient of x^i y^j in a covered band of the open n-by-n grid. Interior entries return Missing."; ',
       'OpenGridTutteBoundary::usage = "OpenGridTutteBoundary[n,x,y] gives the polynomial formed by the 49 highest x-degree rows and the 19 highest y-degree columns."; ',
       'Begin["`Private`"];']
for n in (15,16):
    lines.append(f'highX[{n}] = '+dense_rows(n,48,False)+';')
    lines.append(f'highY[{n}] = '+dense_rows(n,18,True)+';')
lines.extend(['''entry[row_,j_] := If[0 <= j < Length[row], row[[j+1]], 0];
OpenGridBandCoefficient[n:(15|16),i_Integer,j_Integer] := Module[{r=n^2-1,s=(n-1)^2},
  Which[i<0 || j<0 || i>r || j>s, 0,
        i>=r-48, entry[highX[n][[r-i+1]],j],
        j>=s-18, entry[highY[n][[s-j+1]],i],
        True, Missing["OutsideComputedBands",{i,j}]]];
poly[row_,v_] := Fold[#1 v + #2 &,0,Reverse[row]];
OpenGridTutteBoundary[n:(15|16),x_,y_] := Module[{a=highX[n],b=highY[n],r=n^2-1,s=(n-1)^2},
  Total[MapIndexed[x^(r+1-First[#2]) poly[#1,y] &,a]] +
  Total[MapIndexed[y^(s+1-First[#2]) poly[Take[#1,Min[Length[#1],r-48]],x] &,b]]];
End[];
EndPackage[];'''])
Path('OpenGridTutteBands.wl').write_text('\n'.join(line.rstrip() for line in lines)+'\n')
