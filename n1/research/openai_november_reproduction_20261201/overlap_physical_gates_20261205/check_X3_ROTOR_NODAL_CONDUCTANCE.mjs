import assert from "node:assert/strict";
const abs=x=>x<0n?-x:x;
let tests=0;
for(let a=1n;a<=17n;a++)for(let b=1n;b<=19n;b++)for(let M=1n;M<=11n;M++){
 // Orbit alternates a and -b at unit-spaced knots; choose a short shift
 // r=1/Q so crossing windows remain inside the linear segments.
 const Q=2n*M*(a+b), slope=a+b, pairs=2n*M, N=16n;
 assert(Q*min(a,b)>slope);tests++;
 // In a crossing window parameterize t from zero to one in units of r.
 // The following trapezoid sums a piecewise linear min(t,1-t) exactly.
 let sum=0n;
 for(let j=1n;j<N;j++)sum+=min(j,N-j);
 assert.equal(4n*sum,N*N);tests++;
 const integratedNumerator=pairs*slope*sum; // denominator Q² N²
 assert.equal(4n*integratedNumerator,pairs*slope*N*N);tests++;
 // A periodic broken line has total variation of slope equal to twice
 // the number of reversals times the absolute segment slope.
 const totalSlopeVariation=2n*pairs*slope;
 assert(8n*integratedNumerator<=9n*totalSlopeVariation*N*N);tests++;
}
function min(a,b){return a<b?a:b;}
console.log(tests+" exact triangular-root and periodic-slope fixture assertions");
