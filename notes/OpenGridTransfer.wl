(* Exact polynomial transfer for open square and rectangular grids. *)
BeginPackage["OpenGridTransfer`"]
OpenGridTransfer::usage = "OpenGridTransfer[n,x,y] gives the Tutte polynomial of the open n by n square grid. OpenGridTransfer[w,h,x,y] gives the w by h rectangle. The coordinates may be symbols or exact numbers.";
Begin["`Private`"]

(* A state is {frontier partition, weight}. A partition stores the
   smallest live vertex label in each block. *)
combine[rows_] := Map[
  Function[g, {g[[1,1]], Total[g[[All,2]]]}],
  GatherBy[rows, First]
];

horizontal[state_, i_, y_] := Module[{s = state[[1]], c = state[[2]], a, b},
  a = s[[i]]; b = s[[i+1]];
  If[a === b,
    {{s, y*c}},
    {{s, c}, {Replace[s, Max[a,b] -> Min[a,b], {1}], c}}
  ]
];

vertical[state_, i_, x_] := Module[{s = state[[1]], c = state[[2]], old, others, t},
  old = s[[i]];
  others = DeleteCases[Flatten[Position[s, old, {1}, Heads -> False]], i];
  If[others === {},
    {{s, x*c}},
    t = Replace[s, old -> First[others], {1}];
    t[[i]] = i;
    {{s, c}, {t, c}}
  ]
];

OpenGridTransfer[n_Integer?Positive, x_, y_] := OpenGridTransfer[n, n, x, y];

OpenGridTransfer[width_Integer?Positive, height_Integer?Positive, x_, y_] :=
 Module[{w = Min[width,height], h = Max[width,height], states, i, row},
  states = {{Range[w], 1}};
  Do[
    If[row > 1,
      Do[states = combine[Join @@ (vertical[#,i,x]& /@ states)], {i,1,w}]
    ];
    Do[states = combine[Join @@ (horizontal[#,i,y]& /@ states)], {i,1,w-1}],
    {row,1,h}
  ];
  Total[Map[Function[z, With[{b = Length[DeleteDuplicates[z[[1]]]]},
      If[b === 1, z[[2]], z[[2]]*(x-1)^(b-1)]]], states]]
 ];
End[]
EndPackage[]
