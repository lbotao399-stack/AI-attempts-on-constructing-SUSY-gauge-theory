// Checks of the regular, pole-free finite AP scalar Green formula.
const p=1009,mod=x=>((x%p)+p)%p,pow=(a,k)=>{let r=1;a=mod(a);for(;k;k>>=1,a=mod(a*a))if(k&1)r=mod(r*a);return r;};
const inv=a=>{if(!mod(a))throw Error("zero");return pow(a,p-2);};
let checks=0,zeroChecks=0,cmp=(x,y)=>{if(mod(x-y)!==0)throw Error("failed AP identity");checks++;};
for(const N of [6,12,18,24,36,48])for(let a=1;a<=18;a++)for(let b=1;b<=18;b++){
 const w=mod(a*inv(b)),ww=mod(1+w*w),z=mod(a>b?w*w-1:1-w*w),r=mod(2*w*inv(ww+z)),T=mod(1+pow(r,N));
 if(!T||!mod(ww+2*w))continue;
 const scale=mod(mod(1+z*inv(ww+2*w))*inv(ww+z)*inv(T));
 const pre=[0];for(let n=0;n<=N;n++)pre.push(mod(pre.at(-1)+pow(r,n)));
 const H=t=>{const j=Math.floor(t/N),k=t-j*N;return mod((j%2?-1:1)*scale*(pre[N-k]-pre[k]));};
 for(let t=0;t<N;t++){
   cmp(ww*H(t)-w*mod(H(t-1)+H(t+1)),+(t===0));
   cmp(H(t+N),-H(t));
   if(z)cmp(H(t),mod(pow(r,t)-pow(r,N-t))*inv(z)*inv(T));
   else {cmp(H(t),(N-2*t)*inv(4));zeroChecks++;}
 }
}
console.log({checks,zeroChecks,prime:p});
