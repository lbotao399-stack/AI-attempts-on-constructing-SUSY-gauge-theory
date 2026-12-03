const z=[(2n**12n-1n)*(3n**12n+1n),(3n**12n-1n)*(2n**12n+1n)];
const s=[1n,1n,-1n,-1n], zg=[z[0],z[1],z[0],z[1]], abs=x=>x<0n?-x:x;
function evalPair(E,B) {
 let G=0n,A=0n,a=0n,b=0n,e=0n,m=0n,x=0n,y=0n;
 for(let i=0;i<4;i++){
   const p=E[i]*E[i],q=B[i]*B[i],u=E[i]+B[i],X=2n*E[i]*B[i];
   G+=zg[i]*u*u; A-=s[i]*u*u;
   a+=s[i]*p; b+=s[i]*q; e+=zg[i]*p; m+=zg[i]*q;
   x+=zg[i]*X; y-=s[i]*X;
 }
 const direct=G*(b-a)+A*(m-e), red=2n*(b*e-a*m)+(b-a)*x+(m-e)*y;
 if(direct!==red)throw Error('determinant mismatch');
 return {direct,max:2n*(b*e-a*m)+2n*E.reduce((w,v,i)=>w+abs((b-a)*zg[i]-s[i]*(m-e))*abs(v*B[i]),0n)};
}
let state=80465;
function rnd(){state=(Math.imul(state,1664525)+1013904223)>>>0;return BigInt((state>>>13)%11-5);}
for(let j=0;j<4096;j++){
 const E=Array.from({length:4},rnd), B=Array.from({length:4},rnd);
 const {max}=evalPair(E,B);
 let mx=null;
 for(let mask=0;mask<16;mask++){
   const R=evalPair(E,B.map((v,i)=>mask&(1<<i)?-v:v)).direct;
   if(mx===null||R>mx)mx=R;
 }
 if(mx!==max)throw Error('phase-max mismatch');
}
for(let n=2n;n<=257n;n++){
 const E=[n*n,0n,n,0n];
 if(evalPair(E,[0n,0n,-1n,0n]).direct!==4n*z[0]*n**4n*(n-1n))throw Error('positive-control formula');
 if(evalPair(E,[0n,0n,1n,0n]).direct!==-4n*z[0]*n**4n*(n+1n))throw Error('negative-control formula');
}
console.log('4096 exact diagonal spectra; 65536 phase corners; 512 one-gap purity signs.');

