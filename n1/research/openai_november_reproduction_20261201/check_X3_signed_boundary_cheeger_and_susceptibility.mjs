// Exact layer cap inequality and positive contraction polynomial certificates.
let count=0;
const sgn=v=>Math.sign(v);
for(let n=3;n<=15;n++)for(let k=1;k<=79;k++){
 const b=Array.from({length:n},(_,i)=>((i+3)*(i+4)*k)%21-10);
 const a=Array.from({length:n},(_,i)=>1+(i*k)%11);
 const e=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>1+(i+j+(i+1)*(j+1)*k)%13));
 const sig=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>((i+j+1)*(k+1)+(i+1)*(j+1))%3===0?-1:1));
 const mu=a.map((k,i)=>k+e[i].reduce((x,y)=>x+y,0));
 // Double all caps/energies, so no fractions in the checks.
 const energy=b=>e.reduce((z,row,i)=>z+row.reduce((s,w,j)=>s+w*(b[i]-sig[i][j]*b[j])**2,0),0)+2*a.reduce((z,w,i)=>z+w*b[i]**2,0);
 let integral=0,layer=new Set([0]);for(const z of b)layer.add(z*z);
 layer=[...layer].sort((x,y)=>x-y);
 for(let l=0;l+1<layer.length;l++){
  const u=b.map(z=>z*z>layer[l]?sgn(z):0),t=layer[l+1]-layer[l];
  const cap=energy(u);
  let via=0;
  for(let i=0;i<n;i++)if(u[i]){
   via+=2*a[i];
   for(let j=0;j<n;j++){if(!u[j])via+=2*e[i][j];else if(u[i]!==sig[i][j]*u[j])via+=4*e[i][j]}
  }
  if(via!==cap)throw Error('cap enumeration');
  integral+=t*cap;count++;
 }
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
  const x=Math.abs(b[i]),y=Math.abs(b[j]);
  const layerCost=Math.abs(x*x-y*y)+(b[i]*sig[i][j]*b[j]<0?4*Math.min(x*x,y*y):0);
  if(layerCost>Math.abs(b[i]-sig[i][j]*b[j])*(x+y))throw Error('coarea inequality');count++;
 }
 const norm=mu.reduce((z,w,i)=>z+w*b[i]**2,0);
 if(integral**2>4*energy(b)*norm)throw Error('degree and killing coarea bound');count++;
}
for(let k=2;k<61;k++)for(let a=0;a<=k;a++)for(let M=0;M<=12;M++){
 const u=BigInt(a),v=BigInt(k),d=v**BigInt(M);
 let q=0n;for(let j=0;j<=M;j++)q+=u**BigInt(j)*v**BigInt(M-j);
 if((v-u)*q!==v**BigInt(M+1)-u**BigInt(M+1))throw Error('geo telescope');
 if(q*q>BigInt(M+1)*q*d)throw Error('trial norm');count+=2;
}
console.log('passed '+count+' exact signed layer-cap, degree, susceptibility-polynomial bounds');

// passed 152076 exact signed layer-cap, degree, susceptibility-polynomial bounds
