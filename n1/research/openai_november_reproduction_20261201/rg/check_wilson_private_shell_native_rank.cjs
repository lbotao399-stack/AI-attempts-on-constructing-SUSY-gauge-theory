// Node or V8. Exact modular identities for the private-shell proof.
function replay(){
 const p=1009, mod=x=>(x%p+p)%p;
 const inv=x=>{x=mod(x);for(let y=1;y<p;y++)if(mod(x*y)===1)return y;throw Error("zero denominator");};
 const chk=(b,msg)=>{if(!b)throw Error(msg);};
 let determinant=0,cumulant=0,geometry=0;
 for(let m=0;m<p;m++)for(const z of [1,2,5,11]){
   const u=mod(1+m*m);if(!u)continue;
   const d=inv(u),d2=mod(d*d);
   const ds=mod(z*z*(1-m*m)*d2), dzs=mod(2*z*m*d);
   const dv=mod(-2*z*z*m*d2), dzv=mod(2*z*d);
   chk(mod(ds*dzv-dzs*dv)===mod(2*z*z*z*d2),"mass-wave determinant");
   determinant++;
 }
 const sum=a=>a.reduce((x,y)=>mod(x+y),0);
 for(let f=1;f<=250;f++){
  const W=[f+1,-2,4-f,3*f],ref=4+f;
  const R=[f+1,3-f,-2*f,1], J=[1-f,2*f+1,2,3-f], C=[1,4-f,3,2*f];
  const vac=sum(R);if(!vac)continue;
  const Z1=sum(R.map((r,i)=>r*W[i])), B=sum(J), B1=sum(J.map((r,i)=>r*W[i])), Ct=sum(C);
  const lhs=mod(mod(B1+Ct)*inv(vac)-mod(B*Z1)*inv(vac)*inv(vac)%p);
  const R0=mod(Z1-ref*vac),J0=mod(B1-ref*B);
  const rhs=mod(mod(J0+Ct)*inv(vac)-mod(B*R0)*inv(vac)*inv(vac)%p);
  chk(lhs===rhs,"reference score fails to remove cumulant");cumulant++;
  let pair=0;
  for(let i=0;i<W.length;i++)for(let j=0;j<W.length;j++)pair=mod(pair+R[i]*R[j]*(W[i]-W[j])**2);
  chk(mod(pair*inv(2)*inv(vac)**2)===mod(sum(R.map((r,i)=>r*W[i]**2))*inv(vac)-Z1**2*inv(vac)**2%p),"signed two-copy variance");
  cumulant++;
 }
 for(const N of [6,12,18]){
   const x=i=>Array.from({length:4},(_,j)=>Math.floor(i/N**j)%N);
   const sites=Array.from({length:N**4},(_,i)=>x(i)), a=[0,0,0,0], b=[2,0,0,0];
   const eq=(c,d)=>c.every((e,i)=>e===d[i]);const hop=(x,j)=>x.map((v,k)=>k===j?(v+1)%N:v);
   const U=(x,j)=>j===0?(eq(x,a)?1:eq(x,b)?-1:0):0;
   let changed=0;
   for(const s of sites){
    if(s.every(v=>v%3===0))for(let j=0;j<4;j++){
     const q=U(s,j)+U(hop(s,j),j)+U(hop(hop(s,j),j),j);
     chk(q===0,"all retained links identity");geometry++;
    }
    for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
     const marks=[U(s,i),U(hop(s,i),j),-U(hop(s,j),i),-U(s,j)];
     chk(marks.filter(Boolean).length<=1,"shared collinear plaquette");geometry++;
     if(marks.some(Boolean))changed++;
    }
   }
   chk(changed===12,"twelve private plaquettes");geometry++;
 }
 return {determinant,cumulant,geometry,total:determinant+cumulant+geometry};
}
if(typeof console!=="undefined")console.log(replay());
