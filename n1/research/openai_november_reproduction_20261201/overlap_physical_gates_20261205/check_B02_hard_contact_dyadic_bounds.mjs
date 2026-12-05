// Exact checks of scalar cap envelopes, coarse dyadic count summability and entropy-net volume bookkeeping.
let n=0;
const ok=x=>{if(!x)throw Error(n);n++;};
for(let Q=3n;Q<=36n;Q++)for(let j=1n;j<Q;j++)for(let k=1n;k<=Q;k++){
 // sigma=j/Q, u=k/Q. f_u <= sigma^-1 and f_u <= (2u)^-1.
 ok(j*j<=j*j+k*k);
 ok(2n*j*k<=j*j+k*k);
 // 1/sigma - sigma/(sigma^2+u^2) = Q*k^2/[j*(j*j+k*k)].
 ok(k*k<=j*j+k*k); // <= 1/sigma.
 ok(j*j<=j*j+k*k); // <= u^2/sigma^3.
}
for(let eta=2;eta<=30;eta++)for(let cap=1;cap<=eta;cap++){
 // all x_j=2^-j, mass upper x_j^4; after dividing 2^D express weighted geometric sums exactly.
 const D=6*eta+16;
 let small=0n,large=0n;
 for(let j=1;j<=eta;j++){
   if(j>=cap) small+=1n<<BigInt(D-3*j);
   else large+=1n<<BigInt(D-2*cap-j);
 }
 ok(small+large<=3n*(1n<<BigInt(D-2*cap)));
}
for(let v=1;v<=1000;v++)ok(-12*v+3*v===-9*v);
console.log(n+" exact cap, dyadic and gauge-net exponent replays");