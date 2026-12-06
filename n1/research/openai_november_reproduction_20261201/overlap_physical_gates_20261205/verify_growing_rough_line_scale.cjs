// Exact dyadic line-step decay majorants and translated-star drift arithmetic.
const mod=(x,n)=>(x%n+n)%n, distance=(x,n)=>Math.min(mod(x,n),mod(-x,n));
let checks=0;const ck=b=>{if(!b)throw Error(checks);checks++};
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a;}
function add([a,b],[c,d]){const x=a*d+b*c,y=b*d,g=gcd(x,y);return [x/g,y/g];}
for(let N=8;N<=64;N+=4)for(let step=2;step<=6;step++)for(let x=0;x<N;x++)for(let k=2;k<=3;k++){
 let s=[0n,1n];for(let y=0;y<N;y+=step)s=add(s,[1n,BigInt(1+distance(x-y,N))**BigInt(k)]);
 ck(s[0]<=3n*s[1]);
}
for(let N=8n;N<=128n;N+=4n){
 const K=N/4n,V=N**4n;const T=1n,den=24n; // small-angle drift before division by V.
 const nonlinear=K*T*T,linear=K*den*T,local=3n*den*T;
 ck(linear>nonlinear);
 if(K>=4n)ck(linear-nonlinear>local);
 ck(N*N*K<=V);
}
console.log(checks+' exact line-mask and distributed-retune scale tests');
