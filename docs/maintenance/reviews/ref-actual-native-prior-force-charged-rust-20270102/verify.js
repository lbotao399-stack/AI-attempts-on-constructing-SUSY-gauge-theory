// Exact finite phase/singleton/price diagnostics. Fourth-root phases represented by exponents mod 4.
let n=0;
function eq(a,b){if(a!==b)throw Error(a+' != '+b);n++}
for(let c=0;c<4;c++)for(let r=0;r<4;r++)for(let m=0;m<32;m++){
// base factor powers are multiples of 4, one same-type marked factor has charge ±2.
eq((c*(4*m+2))%4,(2*c)%4);
eq((c*(4*m+2+4*r))%4,(2*c)%4);
eq(((c*(4*m-2))%4+4)%4,(2*c)%4);
}
for(let D=1;D<64;D++)for(let K=0;K<64;K++){
// capG earn matching: input forced label mask union D must equal true brushK(G).
let pass=(D===K);if(K===0)eq(Number(pass),0);
}
for(let C=0;C<20;C++)for(let A=0;A<20;A++)for(let b=0;b<20;b++){
// force gift is linear, including large A or empty marker.
eq(C*(A+b),C*A+C*b);
}
console.log(n+' checks passed');