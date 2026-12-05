// Exact integer replay for conservative AP one-link bounds (not an ambient spectral check).
let n=0;
function ok(x){if(!x)throw Error("one-link bound check "+n);n++;}
for(let j=1n;j<=10000n;j++){
 const c=(2n*j+1n)**3n*(2n*j+2n)-(2n*j-1n)**3n*(2n*j);
 ok(c===64n*j**3n+24n*j**2n+16n*j+2n);
 ok(c<=106n*j**3n);
}
for(let N=6n;N<=10000n;N+=2n){
 const J=N/2n;
 ok(4n*(8n+53n*J*(J+1n))<=9n*8n*N*N);
}
// Squared comparisons: 3 sqrt(2)/59 < 73/1000 and 7/54 < 13/100.
ok(18n*1000n**2n<73n**2n*59n**2n);
ok(7n*100n<13n*54n);
console.log(n+" exact integer assertions");
