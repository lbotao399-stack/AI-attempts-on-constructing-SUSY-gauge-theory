// Exact finite integer tests for C pregraph rectangle parent and doubled-midpoint lift.
// These are diagnostic checks only, not proof of physical source receipt.
let parentChecks=0, midpointChecks=0;
const mod=(x,n)=>((x%n)+n)%n;
const cyc=(a,b,n)=>Math.min(mod(a-b,n),mod(b-a,n));
for(const L of [1,3,5,9]) for(const M of [3,7,17]) {
  const N=L*M,h=(L-1)/2;
  for(let x=0;x<N;x++) for(let d=-2*N;d<=2*N;d++){
    const y=mod(x+d,N),px=mod(Math.floor((x+h)/L),M),py=mod(Math.floor((y+h)/L),M);
    const qq=Math.floor((x+h+d)/L)-Math.floor((x+h)/L);
    if(mod(py-px,M)!==mod(qq,M)||L*cyc(px,py,M)>Math.abs(d)+L)throw Error("parent");
    parentChecks++;
  }
  for(let x=0;x<N;x++) for(let y=0;y<N;y++) for(let a=0;a<=1;a++) for(let b=0;b<=1;b++){
    let dd=mod(2*y+b-(2*x+a),2*N);
    if(dd>N)dd-=2*N;
    const d=(dd-b+a)/2;
    if(!Number.isInteger(d)||mod(x+d,N)!==y||2*Math.abs(d)>Math.abs(dd)+1)throw Error("midpoint");
    midpointChecks++;
  }
}
console.log(JSON.stringify({parentChecks,midpointChecks,status:"PASS"}));
