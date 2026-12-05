// Standalone exact replay: run with Node.js.
console.log((() => {
const norm2=v=>v.reduce((s,x)=>s+x*x,0n);
const dot=(x,y)=>x.reduce((s,a,i)=>s+a*y[i],0n);
const rows=(p,z)=>[(p[1]+z[1])/2n,(p[0]+z[0])/2n,(p[0]-z[0])/2n,(z[1]-p[1])/2n];
const P=m=>2n*(m[1]*m[2]-m[0]*m[3]);
const add=(x,y)=>x.map((e,i)=>e+y[i]);
const score=(p,z,n)=>dot(n,z)>0n && dot(n,z)**2n>norm2(p)*norm2(n);
let count=0;
for(let i=-3n;i<=3n;i++)for(let j=-3n;j<=3n;j++)for(let k=-3n;k<=3n;k++)for(let l=-3n;l<=3n;l++){
 const p=[2n*i,2n*j],z=[2n*k,2n*l],r=rows(p,z);
 if(norm2(p)-norm2(z)!==2n*P(r))throw 'pair transform';
 if((P(r)<0n)!==score(p,z,z))throw 'sharp axis';
 count+=2;
}
const a=rows([2n,0n],[4n,0n]),b=rows([2n,0n],[-4n,0n]); 
if(!(P(a)<0n&&P(b)<0n&&P(add(a,b))>0n))throw 'opposed negative axes';
count++;
// Good mass M_g with good pointwise cone budget k, bad exposure M_b e.
for(let g=1n;g<=7n;g++)for(let c=1n;c<=7n;c++)for(let z=-4n;z<=4n;z++)for(let p=-4n;p<=4n;p++){
 const G=[g*2n,0n], Z=[g*6n,0n], Bp=[c*2n*p,0n], Bz=[c*2n*z,0n];
 const goodMargin=g*4n,badDeficit=(2n*c*(p<0n?-p:p))-2n*c*z;
 const totalP=add(G,Bp),totalZ=add(Z,Bz);
 if(goodMargin>badDeficit && !score(totalP,totalZ,[1n,0n]))throw 'complement';
 count++;
}
return count;
})());