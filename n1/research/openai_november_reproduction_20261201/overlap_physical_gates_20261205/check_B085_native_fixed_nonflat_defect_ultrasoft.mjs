// Exact algebra replay, not numerical evidence about actual gauge probabilities.
const p=17497; // prime; p-1=8*3^7
const mod=x=>((x%p)+p)%p;
const pow=(x,n)=>{let r=1;for(x=mod(x);n;n=Math.floor(n/2),x=mod(x*x))if(n%2)r=mod(r*x);return r;};
const inv=x=>{if(!mod(x))throw Error('zero');return pow(x,p-2)};
for(let q=2;q*q<=p;q++)if(p%q===0)throw Error('composite field');
let gen=2;while([2,3].some(q=>pow(gen,(p-1)/q)===1))gen++;
let checks=0;const eq=(a,b)=>{if(mod(a-b))throw Error('nonzero '+[a,b]);checks++};
for(const b of [3,9,27,81,243,729,2187]){
 const z=pow(gen,(p-1)/(2*b)),bi=inv(b),two=inv(2);
 eq(pow(z,b),-1);eq(pow(z,2*b),1);
 const arr=[];let wt=0,C=0,Cpart=0;
 for(let j=0;j<b;j++){
  const a=pow(z,2*j+1),ai=inv(a);
  const U=mod(2*inv(1-a)*bi),V=mod(2*inv(1-ai)*bi),w=mod(U*V),d=mod((1-a)*two),dflip=mod((1-ai)*two);
  eq(mod(d*dflip),mod((d+dflip)*two));
  eq(mod(inv(d)+inv(dflip)),2);
  arr.push([U,V,w,d,dflip]);wt=mod(wt+w);C=mod(C+w*inv(d));Cpart=mod(Cpart+w*inv(dflip));
 }
 eq(wt,1);eq(C,1);eq(Cpart,1);
 for(let h=1;h<=22;h++){
  const alpha=inv(b+h),eta=inv(2*b+h);if(arr.some(q=>!mod(eta+q[3])||!mod(eta+q[4])))continue;
  let K=0,Kflip=0;for(const [U,V,w,d,f] of arr){K=mod(K+w*inv(d+eta));Kflip=mod(Kflip+w*inv(f+eta));}
  eq(K,Kflip);
  const den=mod(1+(alpha-eta)*K);if(!den)continue;
  const compressed=mod(K*inv(den));let y=0;const sol=arr.map(([U,V,w,d])=>mod(U*inv(d+eta)*inv(den)));
  for(let j=0;j<b;j++)y=mod(y+arr[j][1]*sol[j]);eq(y,compressed);
  for(let j=0;j<b;j++)eq(mod((arr[j][3]+eta)*sol[j]+(alpha-eta)*arr[j][0]*y),arr[j][0]);
  const f=mod(eta*K);eq(mod(alpha*y),mod(alpha*inv(eta)*f*inv(1+(alpha*inv(eta)-1)*f)));
 }
}
for(const M of [3,5])for(const b of [9,27,81]){
 const N=M*b,c=Math.floor(b/2),cells=[];
 for(let i=0;i<M;i++)for(let j=0;j<M;j++)for(let k=0;k<M;k++)for(let l=0;l<M;l++)cells.push([i,j,k,l]);
 const keys=new Set(cells.map(B=>B.map((x,i)=>x*b+(i===0?b-1:c)).join(',')));
 for(const B of cells){
   const x=B.map((y,i)=>y*b+(i===0?b-1:c)),y=x.slice();y[0]=(x[0]+1)%N;
   const xp=x.slice();xp[1]++;const yp=y.slice();yp[1]++;
   eq(keys.has(x.join(','))?1:0,1);
   eq(keys.has(xp.join(','))?1:0,0);
   // This x1-x2 plaquette has only the one marked x1 link.
   eq(Math.floor(x[0]/b),B[0]);eq(Math.floor(y[0]/b),(B[0]+1)%M);
   eq(Math.floor(xp[1]/b),B[1]);eq(Math.floor(yp[1]/b),B[1]);
 }
}

for(const b of [3,9,27,81,243])for(let z=2;z<=37;z++)for(let eta=1;eta<=16;eta++){
 const rho=inv(1+2*eta),E=pow(rho,b),e=mod(eta*b);if(!mod(1-z*E))continue;
 let total=0;
 // Resolve the actual twisted shift row by the one-step recurrence and wrap.
 const x=Array(b).fill(0);
 x[0]=mod(mod(mod(2*rho*(1-E))*inv(1-rho))*inv(1-z*E));
 for(let r=1;r<b;r++) x[r]=mod((x[r-1]-2*rho)*inv(rho));
 eq(mod(x[b-1]-rho*z*x[0]),mod(2*rho));
 for(let r=0;r<b;r++)total=mod(total+x[r]);
 const f=mod(eta*total*inv(b));
 const target=mod(1-mod((1-z)*(1-E))*inv(mod(2*e*(1-z*E))));
 eq(f,target);
 if(mod(1-f)){
  const q=mod(f*inv(1-f));
  eq(q,mod(e*(1+z)*inv(1-z)+e*(1+E)*inv(1-E)-1));
 }
}
console.log(checks+' exact AP alias, contact, boundary-defect geometry and general clock checks');
