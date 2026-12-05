// V8 or Node; exact AP two-pole, shifted midpoint, and isotropic factor checks.
function run(){
 const p=1009,M=x=>(x%p+p)%p,X=(a,b)=>M(a*b),rec=x=>{x=M(x);for(let i=1;i<p;i++)if(X(x,i)===1)return i;throw Error("zero");};
 const pow=(x,n)=>{let s=1;for(;n;n>>=1){if(n&1)s=X(s,x);x=X(x,x);}return s;};
 const chk=(b,m)=>{if(!b)throw Error(m);};
 let poles=0,mid=0,scale=0;
 for(const N of [6,12,18,24,36,48])for(let seed=1;seed<180;seed++){
   const r=seed+1,s=M(7*seed+3);
   if(!M(r+s)||!M(1-r*s)||!M(1+pow(r,N))||!M(1+pow(s,N)))continue;
   const A=rec(r+s),alpha=X(A,r),gamma=X(A,s),a=X(A,1+X(r,s));
   const d=rec(X(A,1-X(r,s))),rr=rec(1+pow(r,N)),ss=rec(1+pow(s,N));
   const v=Array.from({length:N},(_,i)=>X(d,i?X(pow(r,i),rr)-X(pow(s,N-i),ss):rr+ss-1));
   for(let i=0;i<N;i++){
     const b=i===0?-v[N-1]:v[i-1],c=i===N-1?-v[0]:v[i+1];
     chk(M(a*v[i]-alpha*b-gamma*c)===(i===0?1:0),"native AP two-pole inverse");poles++;
   }
 }
 for(const N of [6,12,18,24,36,48])for(let seed=2;seed<180;seed++){
   const q=seed,B=M(seed*seed+7);if(!B||!q||!M(1+pow(q,N))||!M(rec(q)-q))continue;
   const dd=X(B,M(q+rec(q))),pref=rec(X(X(B,rec(q)-q),1+pow(q,N)));
   const H=Array.from({length:N},(_,i)=>X(pref,pow(q,i)-pow(q,N-i)));
   for(let i=0;i<N;i++){
    const a=i===0?-H[N-1]:H[i-1],b=i===N-1?-H[0]:H[i+1];
    chk(M(dd*H[i]-B*(a+b))===(i===0?1:0),"exact shifted AP scalar");mid++;
   }
   chk(M(B*H[N/2]-H[N/2+1])===X(pow(q,N/2),rec(X(B,1+pow(q,N)))),"midpoint amplitude");mid++;
 }
 const pf=a=>M(a[0]*a[5]-a[1]*a[4]+a[2]*a[3]);
 for(let f=1;f<=150;f++)for(let z=1;z<=12;z++){
  const a=Array.from({length:6},(_,j)=>M((j+f)*(f+1)+3*j*j)),b=a.map(s=>X(s,z));
  chk(pf(b)===X(z*z,pf(a)),"whole wave Pfaffian scaling");scale++;
  for(let j=0;j<6;j++){
   const b0=[a[j],0], b1=[b[j],0];
   chk(X(b1[0],rec(z))===b0[0],"two-mark cofactor degree");scale++;
  }
 }
 return {poles,mid,scale,total:poles+mid+scale};
}
if(typeof console!=="undefined")console.log(run());
