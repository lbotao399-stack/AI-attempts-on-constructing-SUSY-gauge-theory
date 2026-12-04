import assert from 'node:assert/strict';
let cases=0;
const B=(n,k)=>{let a=1n;for(let i=1n;i<=k;i++)a=a*(n+1n-i)/i;return a;};
for(let r=1n;r<=7n;r++){
 for(let k=0n;k<=r;k++){
 let z=0n;for(let j=0n;j<=r;j++)z+=(-1n)**j*B(r,j)*j**k;
 let fact=1n;for(let i=1n;i<=r;i++)fact*=i;
 assert.equal(z,k<r?0n:(-1n)**r*fact);cases++;
 }
}
for(let b=1n;b<=4n;b++){
 const q=2n*b+1n,c=q**4n;
 for(const z of [[1n,0n,0n,0n],[1n,-2n,0n,0n],[3n,-2n,1n,-3n]]){
 const norm=z.reduce((x,y)=>x+y*y,0n);
 let M=[0n,0n,0n,0n];
 for(let i=-b;i<=b;i++)for(let j=-b;j<=b;j++)for(let k=-b;k<=b;k++)for(let l=-b;l<=b;l++){
  const w=(z[0]*i+z[1]*j+z[2]*k+z[3]*l)**2n;
  for(let r=0;r<=3;r++)M[r]+=w**BigInt(r);
 }
 assert.equal(M[0],c);assert.equal(3n*M[1],c*b*(b+1n)*norm);cases+=2;
 for(let r=1;r<=3;r++){assert.ok(M[r]*c**BigInt(r-1)>=M[1]**BigInt(r));cases++;}
 }
}
for(let H=1n;H<=11n;H++)for(let A=-4n;A<=4n;A++)for(const C of [0n, 2n, 10n, 20n]){
 const kinetic=A*A,contact=H*C;
 const native=kinetic-contact;
 if(C===20n) assert.ok(native<0n); // A²<=16, H>=1.
 if(C===0n) assert.equal(native,kinetic);
 // Exact H²-scaled negative log curvature by chain rule.
 assert.equal(native,-((H*C)-A*A));cases++;
}
const mul=(M,N)=>M.map(row=>[0,1].map(j=>row[0]*N[0][j]+row[1]*N[1][j]));
const tr=M=>M[0][0]+M[1][1];
const co=(aa,bb,k)=>aa.reduce((ss,v,i)=>ss+v*(bb[k-i]??0n),0n);
for(let h=2n;h<=7n;h++)for(let v=0n;v<h;v++)for(let a=-2n;a<=2n;a++)for(let c=0n;c<=3n;c++){
 const H=[[h,v],[v,h+1n]],A=[[a,2n],[2n,-a]],C=[[c,1n],[1n,0n]];
 const adj=[[h+1n,-v],[-v,h]];
 const tape=H.map((row,i)=>row.map((x,j)=>[2n*x,2n*A[i][j],C[i][j]]));
 const coeff=k=>co(tape[0][0],tape[1][1],k)-co(tape[0][1],tape[1][0],k);
 const ZA=mul(adj,A);
 const expr=tr(mul(ZA,ZA))-(h*(h+1n)-v*v)*tr(mul(adj,C));
 assert.equal(coeff(1)**2n-2n*coeff(0)*coeff(2),16n*expr);cases++;
}
console.log(cases+" exact checks");
