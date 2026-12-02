// Exact spin-one low-frequency comparison: integer coordinates p = a/d.
let n=0;
for(let x=-4n;x<=4n;x++) for(let y=-4n;y<=4n;y++) for(let z=-4n;z<=4n;z++) {
  const a=[x,y,z], q=x*x+y*y+z*z;
  const C=[[0n,-z,y],[z,0n,-x],[-y,x,0n]];
  for(let i=0;i<3;i++) for(let j=0;j<3;j++) {
    const s=C[i].reduce((v,c,k)=>v+c*C[k][j],0n);
    if(s!==a[i]*a[j]-(i===j?q:0n)) throw Error("cross square");
    n++;
  }
  for(let d=1n;d<=4n;d++) {
    if((q+d*d)**2n-4n*q*d*d!==(q-d*d)**2n) throw Error("spectral bound");
    n++;
  }
}
console.log(n+" exact spin-one fixture checks");
